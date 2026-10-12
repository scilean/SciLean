import SciLeanReborn
import SciLeanReborn.Examples
import SciLeanReborn.LinearAlgebra.Internal.Spec.Tridiagonal
import SciLeanRebornTests.Check

/-!
# Interpolation tests

`Interp.chebyshevNodes` (through `Impl.Interp.chebyshevNodes` and the GAP(N17) cosine `rcosPi`) at
`Float`, against NumPy `(a + b) / 2 - (b - a) / 2 * cos((2 k + 1) π / (2 n))`
(`reference/plan_values.py`), to `1e-15`; the nodes increase and `n = 0`, `n = 1` are the empty
tensor and the midpoint.

`Interp1D` with `nearest` and `linear` (`eval`, `deriv`, `integral`, `uniform`) on the non-uniform
nodes `[0, 0.5, 1.5, 2, 3.5]` with values `[1, 2, -1, 0.5, 3]`: node reproduction, off-node, tie
and outside values against SciPy `interp1d(fill_value='extrapolate')` (and `numpy.interp` inside the
span), the slopes of the pieces (right-sided at interior nodes, left-sided at the last), exact
integrals of the extended functions, and `Float^[2]` values `(y, 2 y + 1)`. `sin` on `[0, π]` with
5/9/17 uniform nodes: the measured linear max errors and rates (about 4 per halving, NumPy gives
0.07038, 0.01885, 0.004792 and rates 3.73, 3.93). `Examples.uniformLinear` is `5.5`.

`cubicSpline` with all four boundary conditions on the first `n = 2, 3, 4, 5, 9` of the non-uniform
nodes `splX`, values `sin x + x² / 10` (periodic: last value equal to the first), clamped with the
exact end slopes `cos x + x / 5`: values, first derivatives and integrals against SciPy (to a
relative
`1e-13`, `|got − want| ≤ 1e-13 (1 + |want|)`)
`CubicSpline` (`CubicSpline.__call__`, `.derivative()`, `.integrate`, `extrapolate=True`; the table
`splineRefs` is printed by `reference/plan_values.py`), also with `Float^[2]` values `(y, 2 y + 1)`;
node reproduction; a cubic reproduced exactly by the clamped and the not-a-knot spline (with its
derivative and integral in closed form); `sin` on `[0, π]` with 5/9/17 uniform nodes (clamped with
the exact slopes, not-a-knot): measured max errors and rates (SciPy: clamped 1.124e-3, 6.324e-5,
3.889e-6, not-a-knot 7.085e-3, 2.642e-4, 8.439e-6); `Examples.spline` against SciPy.

`lagrange` (barycentric): node reproduction; SciPy `BarycentricInterpolator` (values and
`.derivative`)
for `sin` on 5/9/17 uniform nodes, with the max errors on a dense grid; Runge `1/(1 + 25x²)` on
`[-1, 1]` with 10/20/40 Chebyshev versus uniform nodes (max error on `linspace(-1, 1, 2001)`: the
Chebyshev errors decrease, the uniform ones grow, both against SciPy); the integral of the Runge
interpolant against `quad`; polynomials of degree `n - 1` (`n = 3, 4, 5, 8`) with exact value,
derivative and integral; `Float^[2]` values.

`Interp2D.eval` on the vector-valued data `g(x, y) = (sin x + x y² / 3, cos x · y, x y)`
(`Float^[3]`;
the first component also as scalar `Float` data): `linear` against SciPy `RegularGridInterpolator`
(`method='linear'`) on a 4×3 grid (the grid of `Examples.grid2D`) and on a non-uniform 6×5 grid; the
tensor `notAKnot` and `natural` splines against `CubicSpline` applied to the columns and then to the
rows (to `1e-13`); node reproduction. SciPy's `RegularGridInterpolator(method='cubic')` is not the
tensor not-a-knot spline (it does not reproduce `x y`, error about `5e-6`), so it is no reference.
The references are printed by `reference/plan_values.py`.
-/

open NumLean SciLeanReborn SciLeanRebornTests

/-- Compares the Chebyshev nodes `x` with the NumPy reference `ref` and checks that they
increase. -/
def SciLeanRebornTests.Interp.checkNodes {n : ℕ} (name : String) (x : Float^[n])
    (ref : List Float) : IO Unit := do
  for h : i in 0...n do
    have hi : i < n := (Std.Rco.mem_iff.mp h).2
    expectNear s!"{name} node {i}" x[(⟨i, hi⟩ : Fin n)] ref[i]! 1e-15
    if h1 : i + 1 < n then
      expect s!"{name} nodes increase at {i}" (x[(⟨i, hi⟩ : Fin n)] < x[(⟨i + 1, h1⟩ : Fin n)])

namespace SciLeanRebornTests.Interp

/-- The queries, the SciPy `interp1d` references (`linear` with extrapolation, `nearest`), and the
slopes of the linear pieces (right-sided at interior nodes, left-sided at the last node). -/
def queries : List Float :=
  [-1.0, 0.0, 0.1, 0.25, 0.5, 1.0, 1.2, 1.5, 1.75, 2.0, 2.8, 3.5, 4.5]
def linRef : List Float :=
  [-1.0, 1.0, 1.2, 1.5, 2.0, 0.5, -0.09999999999999964, -1.0, -0.25, 0.5, 1.833333333333333, 3.0,
    4.666666666666667]
def nnRef : List Float := [1.0, 1.0, 1.0, 1.0, 2.0, 2.0, -1.0, -1.0, -1.0, 0.5, 3.0, 3.0, 3.0]
def slopeRef : List Float :=
  [2.0, 2.0, 2.0, 2.0, -3.0, -3.0, -3.0, 3.0, 3.0, 1.6666666666666667, 1.6666666666666667,
    1.6666666666666667, 1.6666666666666667]

/-- The test nodes and values. -/
def tx : Float^[5] := ⊞[0.0, 0.5, 1.5, 2.0, 3.5]
def ty : Float^[5] := ⊞[1.0, 2.0, -1.0, 0.5, 3.0]
/-- The same data with values in `Float^[2]`: `(y, 2 y + 1)`. -/
def ty2 : (Float^[2])^[5] :=
  Tensor.ofFn fun i : Fin 5 => ⊞[ty[i], 2 * ty[i] + 1]

/-- The integration intervals and the exact integrals of the extended `linear` and `nearest`
interpolants. -/
def intervals : List (Float × Float × Float × Float) :=
  [(0.0, 3.5, 3.75, 3.75), (0.2, 2.9, 2.0100000000000002, 1.7499999999999998),
    (-1.0, 0.3, 0.39, 1.35), (3.0, 5.0, 7.666666666666667, 6.0),
    (-0.5, 4.5, 7.833333333333334, 7.25), (1.0, 1.0, 0.0, 0.0)]

/-- Max error of the linear interpolant of `sin` on `[0, π]` with `m` uniform nodes, on a dense
grid. -/
def sinError (m : ℕ) : Float :=
  let xs : Float^[m] := Tensor.ofFn fun i : Fin m => 3.141592653589793 * i.val.toFloat / (m -
      1).toFloat
  let ys : Float^[m] := Tensor.ofFn fun i : Fin m => Float.sin xs[i]
  let p := Interp.interp1D (.linear : Interp.Method Float) xs ys
  (List.range 2001).foldl (fun e k =>
    let x := 3.141592653589793 * k.toFloat / 2000.0
    max e (p.eval x - Float.sin x).abs) 0

/-- The nodes of the spline tests: the first `n` of these. -/
def splX : List Float := [0.0, 0.3, 0.7, 1.0, 1.6, 2.0, 2.2, 3.0, 3.5]
/-- The query points of the spline tests (inside and outside the span). -/
def splQ : List Float := [-0.5, 0.1, 0.45, 0.85, 1.3, 1.9, 2.5, 3.2, 4.0]
/-- The integration intervals of the spline tests. -/
def splI : List (Float × Float) := [(0.2, 1.4), (-0.5, 2.0), (0.0, 3.5), (1.0, 4.0)]

/-- The test function `sin x + x² / 10` and its derivative. -/
def splF (x : Float) : Float := Float.sin x + x * x / 10
def splD (x : Float) : Float := Float.cos x + x / 5

/-- The SciPy reference table: boundary condition, `n`, values, derivatives and integrals. --
generated by `reference/plan_values.py` -/
def splineRefs : List (String × ℕ × List Float × List Float × List Float) :=
  [("natural", 2, [-0.5075336777688992, 0.10150673555377986, 0.4567803099920093,
    0.8628072522071287, 1.319587562199138, 1.928627975521817, 2.537668388844496,
    3.2482155377209554, 4.060269422151194], [1.0150673555377985, 1.0150673555377985,
    1.0150673555377985, 1.0150673555377985, 1.0150673555377985, 1.0150673555377985,
    1.0150673555377985, 1.0150673555377985, 1.0150673555377985], [0.9744646613162864,
    1.9032512916333721, 6.217287552669015, 7.613005166533489]),
   ("natural", 3, [-0.49928155317901113, 0.10233194801276879, 0.4521675012857078,
     0.8373836168006998, 1.2855475482658452, 1.9781407230611594, 2.8712605253907943,
     4.3004387865999325, 6.639342023274514], [0.946987327671217, 1.0212564489802154,
     0.9738712023117096, 0.9645875621480848, 1.0429182760286795, 1.2935765604465796,
     1.7113403678097459, 2.409934290122595, 3.4868365491031987], [0.9504245461731313,
     1.8865839340534987, 7.136453028902831, 9.553750142739506]),
   ("natural", 4, [-0.5070951545215514, 0.10155058787851483, 0.45566988704374084,
     0.8208055172424968, 1.1897242823781022, 1.9077464755795182, 3.2903154629639504,
     6.334276030781851, 12.561522380526423], [1.0114495387471722, 1.0153962479733105,
     0.9955722591654043, 0.8198194780791219, 0.8890431024731862, 1.6274284293432042,
     3.1041990830832407, 5.760335189462889, 10.026561522489658], [0.9150061905868985,
     1.7912446947232665, 8.674635455286023, 13.33212760859506]),
   ("natural", 5, [-0.5042872873627399, 0.10183137459439588, 0.45441128252626617,
     0.824892280146297, 1.1198445351619184, 1.3913026709210918, 1.8333387365780067,
     3.01977674740528, 5.92354267393077], [0.9882846346869812, 1.0175021483424187,
     0.9877738468610516, 0.8344291618898082, 0.49981298457021706, 0.49981298457021706,
     1.0684060842293555, 2.4504032014564285, 4.977483644385932], [0.8981161265299091,
     1.5724163209343884, 5.1780069051957245, 7.099184302525347]),
   ("natural", 9, [-0.50513967349973, 0.10174613598069687, 0.45479335795290543,
     0.8236516587609747, 1.132034988774217, 1.3071806843667655, 1.2204291647034105,
     0.971699376423212, 0.707313536560893], [0.9953168203171497, 1.016862858739676,
     0.990141216171208, 0.8299940902707812, 0.5277419490900357, 0.0572700975373269,
     -0.3112869897902749, -0.3349145287226659, -0.3615079020912705], [0.901104672237397,
     1.55594510651343, 3.3658663924223164, 3.2689898204560977]),
   ("clamped", 2, [-0.45455893271852194, 0.10083109456125974, 0.4551760650798921,
     0.8209489540604473, 1.107001712913106, 1.1315935118254383, 0.553063775788889,
     -1.1684564757200775, -4.930349253977963], [0.7771295587907803, 1.0149776443418626,
     0.9897087343009303, 0.8128477604685294, 0.4252018350446969, -0.4024220598035513,
     -1.5852032814515757, -3.4139941058573235, -6.095969640320661], [0.892943654762978,
     1.4894901791870503, 1.379267979291959, -0.8914834570981696]),
   ("clamped", 3, [-0.4541246739581318, 0.10083543714886364, 0.45517658295577523,
     0.8233629066055752, 1.1230273153114956, 1.1997232030567941, 0.7329217928714926,
     -0.7525916927029823, -4.061274507801877], [0.7748497002987318, 1.015042783155921,
     0.99030534114512, 0.827122134190041, 0.4749722514053898, -0.2722036138105317,
     -1.3366854083632767, -2.9796202738088526, -5.386103335593738], [0.8986621736206112,
     1.523726944708869, 1.8234148965101338, -0.09461229492518874]),
   ("clamped", 4, [-0.45407468635490766, 0.10083593702489589, 0.4551715744322491,
     0.8235185180996607, 1.1315355607493924, 1.26673642763607, 0.9580960476773487,
     -0.15069131973883687, -2.678813183614278], [0.7745872653818051, 1.0150502812964046,
     0.9902726539389493, 0.8299541210711773, 0.5170223503931972, -0.10544286083215493,
     -0.9624484724247976, -2.258721358635984, -4.131076753013299], [0.9010398422648597,
     1.5515239058292665, 2.416054117039876, 1.0475209959515068]),
   ("clamped", 5, [-0.4538917268080309, 0.10083776662036466, 0.455153242743275,
     0.8235810388073197, 1.132138705750723, 1.3040406502148034, 1.1451310883471888,
     0.4590729162907762, -1.1055320459585938], [0.7736267277607025, 1.0150777252284362,
     0.9901530155477501, 0.8301788182646839, 0.5278016006479255, 0.028015933198032,
     -0.5749034204577237, -1.4086588531218478, -2.5334116817477588], [0.9011779405767719,
     1.5636999300489696, 2.9682791637918533, 2.208231646119029]),
   ("clamped", 9, [-0.45386393926394697, 0.1008380444958055, 0.4551504585616118,
     0.8235905343321498, 1.1320451572468402, 1.3072446838571352, 1.2226343959338994,
     0.9657993544246279, 0.8480329703459722], [0.7734808431542615, 1.0150818933600487,
     0.9901348450990008, 0.830212944842263, 0.5275872023780965, 0.05699634000116412,
     -0.30290262992931655, -0.3584807862898378, 0.17509112901006596], [0.9011550265626845,
     1.564436296163219, 3.365053726135233, 3.2940149899518194]),
   ("notAKnot", 2, [-0.5075336777688992, 0.10150673555377986, 0.4567803099920093,
     0.8628072522071287, 1.319587562199138, 1.928627975521817, 2.537668388844496,
     3.2482155377209554, 4.060269422151194], [1.0150673555377985, 1.0150673555377985,
     1.0150673555377985, 1.0150673555377985, 1.0150673555377985, 1.0150673555377985,
     1.0150673555377985, 1.0150673555377985, 1.0150673555377985], [0.9744646613162864,
     1.9032512916333721, 6.217287552669015, 7.613005166533489]),
   ("notAKnot", 3, [-0.5322900515385678, 0.10274455424226328, 0.4526026719183778,
     0.8338732403638288, 1.239129347447716, 1.740479534872338, 2.197268249511558,
     2.6738676662646523, 3.144283592673469], [1.0955255702892213, 1.0212564489802156,
     0.9779327948832959, 0.9284200473439594, 0.872718206362206, 0.7984490850532013,
     0.7241799637441966, 0.6375326555503578, 0.538507160471685], [0.9358447182356038,
     1.7704436615148391, 5.446487540194658, 6.45255014608029]),
   ("notAKnot", 4, [-0.4630952706631817, 0.1010146847203786, 0.4550353009335281,
     0.823764315345315, 1.12668782852521, 1.2145992002193875, 0.7701258939566782,
     -0.6705467427124345, -3.896285361397251], [0.8129802150480621, 1.0154902172406,
     0.9898256478462533, 0.8307544972542185, 0.4863806798079545, -0.2452388598172357,
     -1.2882349133816702, -2.8986089587689436, -5.257997295776948], [0.8998634321804018,
     1.529733518842861, 1.9131990092881785, 0.06284459961867869]),
   ("notAKnot", 5, [-0.4592963925339788, 0.10091971276714852, 0.4551688552427579,
     0.8234170741413176, 1.1338107250174652, 1.2920963140551247, 1.0507680157515316,
     0.10765168331487085, -2.0706869904322667], [0.797468129353817, 1.0151736440631665,
     0.99047858002471, 0.829547562015253, 0.5316506441809545, -0.036617135888517616,
     -0.8003956469565522, -1.938574417103553, -3.5652013727453475], [0.9015829081873317,
     1.5604706858680588, 2.66510966033062, 1.5369280286908789]),
   ("notAKnot", 9, [-0.46129174825253066, 0.10096959666011235, 0.4550987060182776,
     0.8235994621249665, 1.1320429645605607, 1.30723702624029, 1.2223682615287272,
     0.9665114476323964, 0.8310489828758234], [0.8056158318712365, 1.0153399237063792,
     0.9901356282605839, 0.8301815031550013, 0.5276079703553467, 0.05702859490213946,
     -0.3039145722600542, -0.3556364826660786, 0.11032681984285508], [0.9011475557492481,
     1.5632064307398137, 3.3651538342107497, 3.2909942621348645]),
   ("periodic", 2, [0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0], [0.0, 0.0, 0.0, 0.0, 0.0, 0.0,
     0.0, 0.0, 0.0], [0.0, 0.0, 0.0, 0.0]),
   ("periodic", 3, [3.891091529561561, 0.08458894629481654, 0.21411577030875434,
     0.2521807961414224, 5.6336238232347835, 33.19270252608601, 99.12132726826607,
     246.47104226652183, 539.7240012813918], [-20.04758027187152, 1.2688341944222479,
     -1.1736716298405798, 3.3941314700795147, 23.092782338484916, 73.33861643760594,
     150.99126913624758, 276.2252041257235, 465.027732255754], [1.7821833622489156,
     15.505894009119954, 251.78238220437336, 468.6565980518017]),
   ("periodic", 4, [4.637162400622327, -0.018947770906480386, 0.6051672257297924,
     0.33324184314996097, 1.2115546556604584, 23.73167170885241, 97.01895027316672,
     285.060864031366, 691.1162939055555], [-20.264538147877055, 0.6407619856686657,
     1.6884415117473426, -2.8101246072220456, 11.208327955136388, 71.84911261837934,
     180.43219965887758, 367.70621115515655, 661.637490160615], [0.6464928971296532,
     9.640487180608972, 268.69552815703156, 539.5960474991111]),
   ("periodic", 5, [3.012283386886654, 0.04371294675890361, 0.4628146240798186,
     0.8721792498348775, 0.45816522547933314, 0.7711612603019606, 10.818207045978026,
     47.69460118715433, 141.74205164658537], [-14.364240252522794, 0.9230935189599196,
     0.8891888546020216, 1.0331682440079528, -2.2381105035309745, 5.9573994016776535,
     30.208721999313813, 78.79469496059636, 161.08120902277466], [0.740425856072886,
     1.4083065659573124, 40.336428844456165, 92.97817540765269]),
   ("periodic", 9, [3.2329881607223983, 0.035541675286775556, 0.4808359466169037,
     0.8191665090393029, 1.1330612947671095, 1.3112075029817152, 1.3600825415618107,
     0.5420880047119554, 2.625690359574584], [-15.176996341477604, 0.8870104402987113,
     0.9897320924583837, 0.845845529245201, 0.5171134098962846, 0.04024360921210565,
     0.21971558024997173, -2.6666715713165536, 12.641454045035385], [0.9048455145423194,
     2.1749067776311217, 3.2043195418304737, 3.1055972907370224])]

/-- The nodes `splX[0:n]`. -/
def splNodes (n : ℕ) : Float^[n] := Tensor.ofFn fun i : Fin n => splX[i.1]!

/-- The values `sin x + x² / 10` at the nodes (the last equal to the first if `periodic`). -/
def splValues (n : ℕ) (periodic : Bool) : Float^[n] :=
  Tensor.ofFn fun i : Fin n =>
    if periodic && i.1 + 1 == n then splF splX[0]! else splF splX[i.1]!

/-- The boundary condition named `name`, with the exact end slopes for `clamped`; values in `Y`
built from the scalar slope by `lift`. -/
def splBC {Y : Type} (lift : Float → Y) (name : String) (n : ℕ) : Interp.BoundaryCondition Y :=
  match name with
  | "natural" => .natural
  | "clamped" => .clamped (lift (splD splX[0]!)) (lift (splD splX[n - 1]!))
  | "periodic" => .periodic
  | _ => .notAKnot

/-- Compares a spline of scalar values with the SciPy references of `splineRefs`. -/
def checkSplineScalar (name : String) (n : ℕ) (ev dv : List Float) (iv : List Float)
    (tol : Float) : IO Unit := do
  let xs := splNodes n
  let ys := splValues n (name == "periodic")
  let p := Interp.interp1D (.cubicSpline (splBC id name n)) xs ys
  for (q, e, d) in List.zip splQ (List.zip ev dv) |>.map (fun (q, e, d) => (q, e, d)) do
    expectNear s!"spline {name} n={n} eval {q}" (p.eval q) e (tol * (1 + e.abs))
    expectNear s!"spline {name} n={n} deriv {q}" (p.deriv q) d (tol * (1 + d.abs))
  for ((a, b), r) in List.zip splI iv do
    expectNear s!"spline {name} n={n} integral [{a}, {b}]" (p.integral a b) r (tol * (1 + r.abs))
  for h : i in 0...n do
    have hi : i < n := (Std.Rco.mem_iff.mp h).2
    expectNear s!"spline {name} n={n} node {i}" (p.eval xs[(⟨i, hi⟩ : Fin n)]) ys[(⟨i, hi⟩ : Fin n)]
        (tol * (1 + ys[(⟨i, hi⟩ : Fin n)].abs))

/-- The same with `Float^[2]` values `(y, 2 y + 1)`: the components are the scalar spline and
`2 · spline + 1` (the spline is linear in the data). -/
def checkSpline2 (name : String) (n : ℕ) (ev dv : List Float) (iv : List Float)
    (tol : Float) : IO Unit := do
  let xs := splNodes n
  let ys0 := splValues n (name == "periodic")
  let ys : (Float^[2])^[n] := Tensor.ofFn fun i : Fin n => ⊞[ys0[i], 2 * ys0[i] + 1]
  let lift : Float → Float^[2] := fun d => ⊞[d, 2 * d]
  let p := Interp.interp1D (.cubicSpline (splBC lift name n)) xs ys
  for (q, e, d) in List.zip splQ (List.zip ev dv) |>.map (fun (q, e, d) => (q, e, d)) do
    let v := p.eval q
    expectNear s!"spline {name} n={n} eval {q} Float^[2] [0]" v[(0 : Fin 2)] e (tol * (1 + e.abs))
    expectNear s!"spline {name} n={n} eval {q} Float^[2] [1]" v[(1 : Fin 2)] (2 * e + 1) (4 * tol *
        (1 + e.abs))
    let w := p.deriv q
    expectNear s!"spline {name} n={n} deriv {q} Float^[2] [1]" w[(1 : Fin 2)] (2 * d) (4 * tol * (1
        + d.abs))
  for ((a, b), r) in List.zip splI iv do
    expectNear s!"spline {name} n={n} integral [{a}, {b}] Float^[2] [1]"
      (p.integral a b)[(1 : Fin 2)] (2 * r + (b - a)) (4 * tol * (1 + r.abs))

/-- Max error of the `m`-node uniform spline of `sin` on `[0, π]` (clamped with the slopes `1`,
`-1`, or not-a-knot) on a dense grid. -/
def sinSplineError (m : ℕ) (clamped : Bool) : Float :=
  let xs : Float^[m] := Tensor.ofFn fun i : Fin m => 3.141592653589793 * i.val.toFloat / (m -
      1).toFloat
  let ys : Float^[m] := Tensor.ofFn fun i : Fin m => Float.sin xs[i]
  let bc : Interp.BoundaryCondition Float := if clamped then .clamped 1 (-1) else .notAKnot
  let p := Interp.interp1D (.cubicSpline bc) xs ys
  (List.range 2001).foldl (fun e k =>
    let x := 3.141592653589793 * k.toFloat / 2000.0
    max e (p.eval x - Float.sin x).abs) 0

/-- The cubic `x³ − 2x + 1` and its derivative and antiderivative. -/
def cubF (x : Float) : Float := x * x * x - 2 * x + 1
def cubD (x : Float) : Float := 3 * x * x - 2
def cubA (x : Float) : Float := x * x * x * x / 4 - x * x + x

/-- Checks that a spline through five nodes of the cubic reproduces it, with derivative and
integral (relative tolerance `1e-13`). -/
def checkCubic (name : String) (bc : Interp.BoundaryCondition Float) : IO Unit := do
  let xs := splNodes 5
  let ys : Float^[5] := Tensor.ofFn fun i : Fin 5 => cubF xs[i]
  let p := Interp.interp1D (.cubicSpline bc) xs ys
  let tol (v : Float) : Float := 1e-13 * (1 + v.abs)
  for q in splQ do
    expectNear s!"cubic {name} eval {q}" (p.eval q) (cubF q) (tol (cubF q))
    expectNear s!"cubic {name} deriv {q}" (p.deriv q) (cubD q) (tol (cubD q))
  for (a, b) in splI do
    expectNear s!"cubic {name} integral [{a}, {b}]" (p.integral a b) (cubA b - cubA a)
      (tol (cubA b - cubA a))


/-- The query points of the barycentric tests. -/
def baryQ : List Float := [-0.3, 0.1, 0.77, 1.5, 2.2, 3.0, 3.5]

/-- SciPy `BarycentricInterpolator` for `sin` on `[0, π]`: the number of uniform nodes, the values
and
derivatives at `baryQ`, and the max errors of the value and of the derivative on a dense grid
(generated by `reference/plan_values.py`). -/
def baryRefs : List (ℕ × List Float × List Float × Float × Float) :=
  [(5, [-0.2826656789166676, 0.09854737773230192, 0.6960980758417563, 0.997504912138306,
    0.808732894933992, 0.13955298427450077, -0.33296753095062454], [0.8791917868933781,
    0.9866933657907895, 0.7204066931623212, 0.0704596981444124, -0.5892453859045337,
    -0.9847012093277255, -0.8422834850792957], 0.001812102808146393, 0.018031614700923182),
   (9, [-0.2955011339038525, 0.09983300182987195, 0.6961352413814942, 0.9974949870186053,
     0.8084963922946095, 0.14111960737533624, -0.3507520060893504], [0.9551676487524214,
     0.9950036785559507, 0.7179104814353385, 0.07073719051270005, -0.5885011265265062,
     -0.9899935114831918, -0.9362050178732519], 4.17414710796038e-07, 9.353535830314286e-06),
   (17, [-0.29552020672117946, 0.09983341664686612, 0.6961352386273566, 0.9974949866040544,
     0.8084964038195904, 0.14112000805990244, -0.3507832278264257], [0.9553364895536514,
     0.9950041652781384, 0.7179106696109425, 0.07073720166770295, -0.5885011172553462,
     -0.9899924966007022, -0.9364566866949967], 1.3265083476099448e-13, 3.637978807091713e-12)]

/-- Runge `1/(1 + 25 x²)` on `[-1, 1]`: the number of nodes, the max errors on `linspace(-1, 1,
2001)`
at Chebyshev and at uniform nodes, and the integral of the Chebyshev interpolant (`quad`). -/
def rungeRefs : List (ℕ × Float × Float × Float) :=
  [(10, 0.2691783353450814, 0.3002939878926162, 0.5259711610228505),
   (20, 0.037590328892906366, 8.578565107210496, 0.5489233775473976),
   (40, 0.000707015931498467, 14464.591388960067, 0.549360183629257)]

/-- The `m` uniform nodes of `[0, π]` and `sin` at them. -/
def sinNodes (m : ℕ) : Float^[m] :=
  Tensor.ofFn fun i : Fin m => 3.141592653589793 * i.val.toFloat / (m - 1).toFloat

/-- Max error of the barycentric interpolant of `sin` (value, derivative) on a dense grid. -/
def sinBaryErrors (m : ℕ) : Float × Float :=
  let xs := sinNodes m
  let ys : Float^[m] := Tensor.ofFn fun i : Fin m => Float.sin xs[i]
  let p := Interp.interp1D (.lagrange : Interp.Method Float) xs ys
  (List.range 2001).foldl (fun (e, d) k =>
    let x := 3.141592653589793 * k.toFloat / 2000.0
    (max e (p.eval x - Float.sin x).abs, max d (p.deriv x - Float.cos x).abs)) (0, 0)

/-- The Runge function. -/
def runge (x : Float) : Float := 1 / (1 + 25 * x * x)

/-- Chebyshev (`cheb`) or uniform nodes on `[-1, 1]`, and the Runge interpolant at them. -/
def rungeInterp (m : ℕ) (cheb : Bool) : Interp.Interp1D Float Float m :=
  let xs : Float^[m] :=
    if cheb then Interp.chebyshevNodes m (-1) 1
    else Tensor.ofFn fun i : Fin m => -1 + 2 * i.val.toFloat / (m - 1).toFloat
  Interp.interp1D (.lagrange : Interp.Method Float) xs (Tensor.ofFn fun i : Fin m => runge xs[i])

/-- Max error of the Runge interpolant on `linspace(-1, 1, 2001)`. -/
def rungeError (m : ℕ) (cheb : Bool) : Float :=
  let p := rungeInterp m cheb
  (List.range 2001).foldl (fun e k =>
    let x := -1 + 2 * k.toFloat / 2000.0
    max e (p.eval x - runge x).abs) 0

/-- The polynomial `xⁿ⁻¹ − x + 2` (degree `n - 1`), its derivative and antiderivative. -/
def polyF (n : ℕ) (x : Float) : Float := x ^ (n - 1).toFloat - x + 2
def polyD (n : ℕ) (x : Float) : Float := (n - 1).toFloat * x ^ (n - 2).toFloat - 1
def polyA (n : ℕ) (x : Float) : Float := x ^ n.toFloat / n.toFloat - x * x / 2 + 2 * x

/-- A polynomial of degree `n - 1` is reproduced by the Lagrange interpolant on `n` nodes of
`splX`, with exact derivative and integral (`⌈n/2⌉`-point Gauss–Legendre). -/
def checkPoly (n : ℕ) : IO Unit := do
  let xs := splNodes n
  let ys : Float^[n] := Tensor.ofFn fun i : Fin n => polyF n xs[i]
  let p := Interp.interp1D (.lagrange : Interp.Method Float) xs ys
  for q in splQ do
    expectNear s!"lagrange poly n={n} eval {q}" (p.eval q) (polyF n q) (1e-11 * (1 + (polyF n
        q).abs))
    expectNear s!"lagrange poly n={n} deriv {q}" (p.deriv q) (polyD n q)
      (1e-10 * (1 + (polyD n q).abs))
  for (a, b) in splI do
    expectNear s!"lagrange poly n={n} integral [{a}, {b}]" (p.integral a b) (polyA n b - polyA n a)
      (1e-11 * (1 + (polyA n b - polyA n a).abs))

end SciLeanRebornTests.Interp

/-- `nearest` and `linear` tests; throws on failure. -/
def SciLeanRebornTests.Interp.runPiecewise : IO Unit := do
  -- `nearest` and `linear` against SciPy
  let pl := Interp.interp1D (.linear : Interp.Method Float) Interp.tx Interp.ty
  let pn := Interp.interp1D (.nearest : Interp.Method Float) Interp.tx Interp.ty
  for (q, l, nn, d) in List.zip Interp.queries (List.zip Interp.linRef (List.zip Interp.nnRef
      Interp.slopeRef)) |>.map (fun (q, l, nn, d) => (q, l, nn, d)) do
    expectNear s!"linear eval {q} (interp1d)" (pl.eval q) l 1e-14
    expectNear s!"nearest eval {q} (interp1d)" (pn.eval q) nn 1e-15
    expectNear s!"linear deriv {q}" (pl.deriv q) d 1e-14
    expectNear s!"nearest deriv {q}" (pn.deriv q) 0 0
  -- node reproduction (both methods) and `numpy.interp` inside the span
  for h : i in 0...5 do
    have hi : i < 5 := (Std.Rco.mem_iff.mp h).2
    expectNear s!"linear node {i}" (pl.eval Interp.tx[(⟨i, hi⟩ : Fin 5)]) Interp.ty[(⟨i, hi⟩ : Fin
        5)] 1e-15
    expectNear s!"nearest node {i}" (pn.eval Interp.tx[(⟨i, hi⟩ : Fin 5)]) Interp.ty[(⟨i, hi⟩ : Fin
        5)] 0
  expectNear "numpy.interp 1.2" (pl.eval 1.2) (-0.09999999999999964) 1e-14
  -- integrals
  for (a, b, l, nn) in Interp.intervals do
    expectNear s!"linear integral [{a}, {b}]" (pl.integral a b) l 1e-13
    expectNear s!"nearest integral [{a}, {b}]" (pn.integral a b) nn 1e-13
  -- `Float^[2]` values `(y, 2 y + 1)`
  let pl2 := Interp.interp1D (.linear : Interp.Method (Float^[2])) Interp.tx Interp.ty2
  let pn2 := Interp.interp1D (.nearest : Interp.Method (Float^[2])) Interp.tx Interp.ty2
  for (q, l, nn, d) in List.zip Interp.queries (List.zip Interp.linRef (List.zip Interp.nnRef
      Interp.slopeRef)) |>.map (fun (q, l, nn, d) => (q, l, nn, d)) do
    let v := pl2.eval q
    expectNear s!"linear eval {q} Float^[2] [0]" v[(0 : Fin 2)] l 1e-14
    expectNear s!"linear eval {q} Float^[2] [1]" v[(1 : Fin 2)] (2 * l + 1) 1e-13
    let w := pn2.eval q
    expectNear s!"nearest eval {q} Float^[2] [0]" w[(0 : Fin 2)] nn 1e-15
    expectNear s!"nearest eval {q} Float^[2] [1]" w[(1 : Fin 2)] (2 * nn + 1) 1e-14
    expectNear s!"linear deriv {q} Float^[2] [1]" (pl2.deriv q)[(1 : Fin 2)] (2 * d) 1e-13
  for (a, b, l, nn) in Interp.intervals do
    expectNear s!"linear integral [{a}, {b}] Float^[2] [1]" (pl2.integral a b)[(1 : Fin 2)]
      (2 * l + (b - a)) 1e-12
    expectNear s!"nearest integral [{a}, {b}] Float^[2] [1]" (pn2.integral a b)[(1 : Fin 2)]
      (2 * nn + (b - a)) 1e-12

/-- Cubic spline tests; throws on failure. -/
def SciLeanRebornTests.Interp.runSplines : IO Unit := do
  -- cubic splines against SciPy `CubicSpline`, all four boundary conditions
  for (name, n, ev, dv, iv) in Interp.splineRefs do
    Interp.checkSplineScalar name n ev dv iv 1e-13
    Interp.checkSpline2 name n ev dv iv 1e-13
  -- a cubic is reproduced exactly by the clamped and the not-a-knot spline
  Interp.checkCubic "clamped" (.clamped (Interp.cubD Interp.splX[0]!) (Interp.cubD Interp.splX[4]!))
  Interp.checkCubic "notAKnot" .notAKnot
  -- `sin` on `[0, π]`: measured errors and rates
  for (clamped, name, refs) in [(true, "clamped", [1.1240001294875457e-3, 6.324039381622182e-5,
      3.889349424412991e-6]),
      (false, "not-a-knot", [7.0847640902158004e-3, 2.642266768006496e-4, 8.43904220196312e-6])] do
    let e5 := Interp.sinSplineError 5 clamped
    let e9 := Interp.sinSplineError 9 clamped
    let e17 := Interp.sinSplineError 17 clamped
    IO.println s!"{name} spline sin max errors: {e5} {e9} {e17}; rates {e5 / e9} {e9 / e17}"
    expect s!"{name} spline sin rates" (e5 / e9 ≥ 10 && e9 / e17 ≥ 10) s!"{e5 / e9} {e9 / e17}"
    for (e, r) in List.zip [e5, e9, e17] refs do
      expect s!"{name} spline sin error vs SciPy" ((e - r).abs ≤ 0.02 * r) s!"{e} vs {r}"
  -- `Examples.spline`: the natural spline through five points, value and slope at `0.3`
  expectNear "Examples.spline value" Examples.spline.1 0.9440000000000001 1e-13
  expectNear "Examples.spline slope" Examples.spline.2 (-2.16) 1e-13

/-- Barycentric Lagrange tests; throws on failure. -/
def SciLeanRebornTests.Interp.runBarycentric : IO Unit := do
  -- barycentric Lagrange: SciPy `BarycentricInterpolator` for `sin` on 5/9/17 uniform nodes
  for (m, ev, dv, ee, de) in Interp.baryRefs do
    let xs := Interp.sinNodes m
    let ys : Float^[m] := Tensor.ofFn fun i : Fin m => Float.sin xs[i]
    let p := Interp.interp1D (.lagrange : Interp.Method Float) xs ys
    for (q, e, d) in List.zip Interp.baryQ (List.zip ev dv) |>.map (fun (q, e, d) => (q, e, d)) do
      -- outside the span the degree-16 interpolant extrapolates, which amplifies rounding (the
      -- measured differences to SciPy are 8e-11 .. 2.5e-10 for the value, 4e-7 .. 1.1e-6 for the
      -- derivative); inside they are below 1e-12
      let outside : Bool := q < 0 || q > 3.141592653589793
      let te : Float := if m == 17 && outside then 1e-9 else 1e-12
      let td : Float := if m == 17 && outside then 1e-5 else 1e-11
      expectNear s!"lagrange sin m={m} eval {q}" (p.eval q) e (te * (1 + e.abs))
      expectNear s!"lagrange sin m={m} deriv {q}" (p.deriv q) d (td * (1 + d.abs))
    for h : i in 0...m do
      have hi : i < m := (Std.Rco.mem_iff.mp h).2
      expectNear s!"lagrange sin m={m} node {i}" (p.eval xs[(⟨i, hi⟩ : Fin m)])
        ys[(⟨i, hi⟩ : Fin m)] 0
    let (e, d) := Interp.sinBaryErrors m
    IO.println s!"lagrange sin {m} nodes: max error {e} (SciPy {ee}), derivative {d} (SciPy {de})"
    expect s!"lagrange sin m={m} max error" ((e - ee).abs ≤ 0.05 * ee + 1e-12) s!"{e} vs {ee}"
    expect s!"lagrange sin m={m} max derivative error" ((d - de).abs ≤ 0.05 * de + 1e-10)
        s!"{d} vs {de}"
  -- Runge: Chebyshev versus uniform nodes
  let mut chebErrs : List Float := []
  let mut uniErrs : List Float := []
  for (m, ce, ue, ci) in Interp.rungeRefs do
    let c := Interp.rungeError m true
    let u := Interp.rungeError m false
    IO.println s!"Runge {m} nodes: Chebyshev error {c} (SciPy {ce}), uniform error {u} (SciPy {ue})"
    expect s!"Runge m={m} Chebyshev error" ((c - ce).abs ≤ 1e-5 * ce + 1e-13) s!"{c} vs {ce}"
    expect s!"Runge m={m} uniform error" ((u - ue).abs ≤ 1e-4 * ue) s!"{u} vs {ue}"
    chebErrs := chebErrs ++ [c]
    uniErrs := uniErrs ++ [u]
    let I := (Interp.rungeInterp m true).integral (-1) 1
    expectNear s!"Runge m={m} integral of the Chebyshev interpolant (quad)" I ci 1e-12
  expect "Runge Chebyshev errors decrease" (chebErrs[0]! > chebErrs[1]! && chebErrs[1]! >
      chebErrs[2]!)
  expect "Runge uniform errors grow" (uniErrs[0]! < uniErrs[1]! && uniErrs[1]! < uniErrs[2]!)
  expectNear "Runge integral n=40 vs exact" ((Interp.rungeInterp 40 true).integral (-1) 1)
    0.5493603067780064 1e-6
  -- polynomials of degree `n - 1`: exact value, derivative and integral
  for n in [3, 4, 5, 8] do Interp.checkPoly n
  -- `Float^[2]` values
  let xs5 := Interp.splNodes 5
  let ys2 : (Float^[2])^[5] :=
    Tensor.ofFn fun i : Fin 5 => ⊞[Interp.polyF 5 xs5[i], 2 * Interp.polyF 5 xs5[i] + 1]
  let p2 := Interp.interp1D (.lagrange : Interp.Method (Float^[2])) xs5 ys2
  expectNear "lagrange Float^[2] eval" (p2.eval 1.3)[(1 : Fin 2)] (2 * Interp.polyF 5 1.3 + 1) 1e-10
  expectNear "lagrange Float^[2] deriv" (p2.deriv 1.3)[(1 : Fin 2)] (2 * Interp.polyD 5 1.3) 1e-10
  expectNear "lagrange Float^[2] integral" (p2.integral 0.2 1.7)[(1 : Fin 2)]
    (2 * (Interp.polyA 5 1.7 - Interp.polyA 5 0.2) + 1.5) 1e-10

/-- Tests of `n ≤ 1`, `uniform` and the `linear` convergence; throws on failure. -/
def SciLeanRebornTests.Interp.runSmall : IO Unit := do
  -- `n = 0` and `n = 1`, every method
  let e : Float^[0] := Tensor.ofFn fun i : Fin 0 => i.elim0
  let one : Float^[1] := ⊞[2.0]
  let oney : Float^[1] := ⊞[7.0]
  for (name, m) in [("nearest", Interp.Method.nearest), ("linear", .linear),
      ("cubicSpline", .cubicSpline), ("lagrange", .lagrange)] do
    let p0 := Interp.interp1D m e e
    expectNear s!"{name} n=0 eval" (p0.eval 1.0) 0 0
    expectNear s!"{name} n=0 deriv" (p0.deriv 1.0) 0 0
    expectNear s!"{name} n=0 integral" (p0.integral 0.0 3.0) 0 0
    let p1 := Interp.interp1D m one oney
    expectNear s!"{name} n=1 eval" (p1.eval (-5.0)) 7 0
    expectNear s!"{name} n=1 deriv" (p1.deriv 2.0) 0 0
    expectNear s!"{name} n=1 integral" (p1.integral 1.0 4.0) 21 1e-14
  -- uniform nodes
  let u := Interp.Interp1D.uniform (.linear : Interp.Method Float) 0 1 (⊞[0.0, 1, 4, 9, 16] :
      Float^[5])
  for h : i in 0...5 do
    have hi : i < 5 := (Std.Rco.mem_iff.mp h).2
    expectNear s!"uniform node {i}" u.nodes[(⟨i, hi⟩ : Fin 5)] (i.toFloat / 4) 1e-15
  let u1 := Interp.Interp1D.uniform (.linear : Interp.Method Float) 3 9 (⊞[1.0] : Float^[1])
  expectNear "uniform n=1 node" u1.nodes[(0 : Fin 1)] 3 0
  expectNear "Examples.uniformLinear" Examples.uniformLinear 5.5 1e-12
  -- `sin` on `[0, π]`, 5/9/17 uniform nodes: measured max errors and rates
  let e5 := Interp.sinError 5
  let e9 := Interp.sinError 9
  let e17 := Interp.sinError 17
  IO.println s!"linear sin max errors: {e5} {e9} {e17}; rates {e5 / e9} {e9 / e17}"
  expect "linear sin rate 5→9" (3.5 ≤ e5 / e9 && e5 / e9 ≤ 4.2) s!"{e5 / e9}"
  expect "linear sin rate 9→17" (3.7 ≤ e9 / e17 && e9 / e17 ≤ 4.2) s!"{e9 / e17}"
  expect "linear sin errors" (e5 ≤ 0.0704 && e17 ≤ 0.0048)

/-- Chebyshev node tests; throws on failure. -/
def SciLeanRebornTests.Interp.runChebyshev : IO Unit := do
  Interp.checkNodes "chebyshevNodes 5 (-1) 1" (Interp.chebyshevNodes 5 (-1.0) 1.0)
    [-0.9510565162951535, -0.5877852522924731, -6.123233995736766e-17, 0.587785252292473,
      0.9510565162951535]
  Interp.checkNodes "chebyshevNodes 20 0 3" (Interp.chebyshevNodes 20 0.0 3.0)
    [0.00462399940030811, 0.041445119403485275, 0.11418070123307, 0.22103975346886173,
      0.35939105159995366, 0.5258279275047244, 0.7162521529260766, 0.9259748514523652,
      1.149831954216142, 1.3823113564082325, 1.6176886435917672, 1.850168045783858,
      2.0740251485476344, 2.283747847073923, 2.4741720724952754, 2.6406089484000463,
      2.7789602465311383, 2.88581929876693, 2.9585548805965147, 2.995376000599692]
  -- n = 1: the midpoint `(a + b) / 2` (the cosine of `π / 2`, about `6e-17`)
  let one : Float^[1] := Interp.chebyshevNodes 1 2.0 6.0
  expectNear "chebyshevNodes 1 2 6" one[(0 : Fin 1)] 4 1e-15
  -- n = 0: the empty tensor
  let none : Float^[0] := Interp.chebyshevNodes 0 0.0 1.0
  expect "chebyshevNodes 0" (decide (none.size = 0))

/-- The grid data of the 2D tests. -/
def SciLeanRebornTests.Interp.g2 (x y : Float) : Float^[3] :=
  ⊞[Float.sin x + x * y * y / 3, Float.cos x * y, x * y]

/-- Checks `Interp2D.eval` with `method` on the grid `xs × ys` against the SciPy references. -/
def SciLeanRebornTests.Interp.check2D {n m : ℕ} (name : String) (method : Interp.Method (Float^[3]))
    (xs : Float^[n]) (ys : Float^[m]) (qs : List (Float × Float)) (refs : List (List Float))
    (tol : Float) : IO Unit := do
  let values : (Float^[3])^[n, m] := Tensor.ofFn fun ij : Fin n × Fin m =>
    Interp.g2 xs[ij.1] ys[ij.2]
  let p := Interp.Interp2D.mk method xs ys values
  for ((qx, qy), ref) in List.zip qs refs do
    let v := p.eval qx qy
    expectNear s!"{name} ({qx}, {qy}) [0]" v[(0 : Fin 3)] ref[0]! (tol * (1 + ref[0]!.abs))
    expectNear s!"{name} ({qx}, {qy}) [1]" v[(1 : Fin 3)] ref[1]! (tol * (1 + ref[1]!.abs))
    expectNear s!"{name} ({qx}, {qy}) [2]" v[(2 : Fin 3)] ref[2]! (tol * (1 + ref[2]!.abs))
  -- node reproduction
  for i in List.finRange n do
    for j in List.finRange m do
      let v := p.eval xs[i] ys[j]
      let w := values[i, j]
      expectNear s!"{name} node ({i}, {j}) [0]" v[(0 : Fin 3)] w[(0 : Fin 3)] 1e-14
      expectNear s!"{name} node ({i}, {j}) [1]" v[(1 : Fin 3)] w[(1 : Fin 3)] 1e-14
      expectNear s!"{name} node ({i}, {j}) [2]" v[(2 : Fin 3)] w[(2 : Fin 3)] 1e-14

/-- `Interp2D.eval` tests; throws on failure. -/
def SciLeanRebornTests.Interp.run2D : IO Unit := do
  let g1x : Float^[4] := ⊞[0.0, 1, 2, 3]
  let g1y : Float^[3] := ⊞[0.0, 1, 2]
  let g1q : List (Float × Float) :=
    [(1.5, 0.5), (0.3, 1.7), (2.9, 0.1), (1.0, 2.0), (0.0, 0.0), (2.2, 1.0)]
  let g1lin : List (List Float) :=
    [[1.1253842058167893, 0.03103886733024934, 0.75], [0.562441295442369, 1.4655541759927513, 0.51],
     [0.31460441660311544, -0.09326079305951152, 0.29], [2.1748043181412298, 1.0806046117362795,
       2.0],
     [0.0, 0.0, 0.0], [1.488995276405852, -0.5309159685578031, 2.2]]
  Interp.check2D "grid 4x3 linear" .linear g1x g1y g1q g1lin 1e-13
  let g2x : Float^[6] := ⊞[0.0, 0.4, 1.1, 1.5, 2.6, 3.0]
  let g2y : Float^[5] := ⊞[-1.0, -0.2, 0.5, 1.3, 2.0]
  let g2q : List (Float × Float) :=
    [(0.2, -0.7), (1.3, 0.9), (2.8, 1.8), (1.5, 0.5), (0.9, 0.0), (2.0, -0.9)]
  Interp.check2D "grid 6x5 linear" .linear g2x g2y g2q
    [[0.23737583782099192, -0.6723713479010097, -0.14], [1.3646845066660784, 0.2359499953919761,
      1.17],
     [3.4456440232739993, -1.6621931249724533, 5.04], [1.1224949866040546, 0.03536860083385145,
       0.75],
     [0.7778390692749254, 0.0, 0.0], [1.365073646551362, 0.31581986374133336, -1.8]] 1e-13
  Interp.check2D "grid 6x5 notAKnot" (.cubicSpline .notAKnot) g2x g2y g2q
    [[0.23229828938052022, -0.6868832394644838, -0.14], [1.31528034129174, 0.24062037309448112,
      1.17],
     [3.3613722245428845, -1.6994182706537566, 5.04], [1.1224949866040546, 0.03536860083385145,
       0.75],
     [0.7822064679832095, 0.0, 0.0], [1.44226551267499, 0.37102602302856275, -1.8]] 1e-13
  Interp.check2D "grid 6x5 natural" (.cubicSpline .natural) g2x g2y g2q
    [[0.23553773410235343, -0.6804574735519204, -0.14], [1.310588189258338, 0.2405359906570281,
      1.17],
     [3.4008424189470032, -1.6812822915620265, 5.04], [1.1224949866040546, 0.03536860083385145,
       0.75],
     [0.7792295725000034, 0.0, 0.0], [1.4686366002597202, 0.3777553395810298, -1.8]] 1e-13
  -- scalar values: the first component of the 6x5 grid
  let vs : Float^[6, 5] := Tensor.ofFn fun ij : Fin 6 × Fin 5 =>
    (Interp.g2 g2x[ij.1] g2y[ij.2])[(0 : Fin 3)]
  let ps := Interp.Interp2D.mk (.linear : Interp.Method Float) g2x g2y vs
  expectNear "scalar linear (0.2, -0.7)" (ps.eval 0.2 (-0.7)) 0.23737583782099192 1e-13
  expectNear "scalar linear (2.8, 1.8)" (ps.eval 2.8 1.8) 3.4456440232739993 1e-13
  let pc := Interp.Interp2D.mk (.cubicSpline .notAKnot : Interp.Method Float) g2x g2y vs
  expectNear "scalar notAKnot (1.3, 0.9)" (pc.eval 1.3 0.9) 1.31528034129174 1e-13
  -- `Examples.grid2D`: the 4x3 grid, bilinear at (1.5, 0.5)
  let v1 : (Float^[3])^[4, 3] := Tensor.ofFn fun ij : Fin 4 × Fin 3 =>
    Interp.g2 g1x[ij.1] g1y[ij.2]
  let e := Examples.grid2D v1
  expectNear "Examples.grid2D [0]" e[(0 : Fin 3)] 1.1253842058167893 1e-13
  expectNear "Examples.grid2D [1]" e[(1 : Fin 3)] 0.03103886733024934 1e-13
  expectNear "Examples.grid2D [2]" e[(2 : Fin 3)] 0.75 1e-13

/-- Runs the Interpolation tests; throws on failure. -/
def SciLeanRebornTests.Interp.run : IO Unit := do
  SciLeanRebornTests.Interp.runPiecewise
  SciLeanRebornTests.Interp.runSplines
  SciLeanRebornTests.Interp.runBarycentric
  SciLeanRebornTests.Interp.runSmall
  SciLeanRebornTests.Interp.runChebyshev
  SciLeanRebornTests.Interp.run2D

/-! ## Axiom audit

The base theorems of the area depend only on the three standard axioms, except
`Interp1D.cubicSpline_clamped_error_le`, which also depends on `sorryAx` through the one
`Proof: hard` Theory theorem (`Theory.Interp.cubicSpline_clamped_error_le`, Hall–Meyer). The
tridiagonal solve theorem used by the splines is pinned too. -/

/--
info: 'SciLeanReborn.Interp.Interp1D.eval_node' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.Interp.Interp1D.eval_node

/--
info: 'SciLeanReborn.Interp.Interp1D.eval_linear' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.Interp.Interp1D.eval_linear

/--
info: 'SciLeanReborn.Interp.Interp1D.linear_error_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.Interp.Interp1D.linear_error_le

/--
info: 'SciLeanReborn.Interp.Interp1D.cubicSpline_smooth' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.Interp.Interp1D.cubicSpline_smooth

/--
info: 'SciLeanReborn.Interp.Interp1D.cubicSpline_clamped_error_le' depends on axioms:
[propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.Interp.Interp1D.cubicSpline_clamped_error_le

/--
info: 'SciLeanReborn.Interp.Interp1D.eval_lagrange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.Interp.Interp1D.eval_lagrange

/--
info: 'SciLeanReborn.Interp.chebyshevNodes_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.Interp.chebyshevNodes_eq

/--
info: 'SciLeanReborn.Interp.Interp1D.lagrange_chebyshev_error_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.Interp.Interp1D.lagrange_chebyshev_error_le

/--
info: 'SciLeanReborn.Interp.Interp2D.eval_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.Interp.Interp2D.eval_eq

/--
info: 'SciLeanReborn.Spec.LinearAlgebra.Tridiagonal.solve_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.Spec.LinearAlgebra.Tridiagonal.solve_spec
