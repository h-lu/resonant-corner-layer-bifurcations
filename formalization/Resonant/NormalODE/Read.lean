module
public import Resonant.NormalODE.Forcing
public import TauCeti.Analysis.Calculus.Bilinear

@[expose] public noncomputable section
namespace Corner.NormalODE
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {O K : Set X} {x y e : X} {F G U : X → Line} {σ t s : ℝ}
    {m n : ℤ} {i j k l : ℕ} {p q : X → ℝ} {u f V : Line}


open Tangential.LineForm Energy
variable {W : Weight} {a : X → graph W}

lemma rep_sum (A B : graph W) : rep (A+B) = rep A + rep B := by
  apply ((rep_cont _).ae_eq_iff_eq volume ((rep_cont A).add (rep_cont B))).mp
  refine (rep_ae _).symm.trans ?_
  rw [map_add]
  filter_upwards [Lp.coeFn_add (J W A) (J W B),rep_ae A,rep_ae B] with t ht ha hb
  rw [ht,Pi.add_apply,ha,hb,Pi.add_apply]

def value (W : Weight) (t : ℝ) : graph W →L[ℝ] ℝ := by
  let L : graph W →ₗ[ℝ] ℝ :=
    { toFun := fun A => rep A t
      map_add' := fun A B => congrFun (rep_sum A B) t
      map_smul' := fun r A => congrFun (rep_scalar A r) t }
  refine L.mkContinuous 2 ?_
  intro A
  by_cases hz : A = 0
  · simp [hz]
  have hp := norm_pos_iff.mpr hz
  have hh := rep_bound (‖A‖⁻¹ • A) (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']) t
  change ‖L (‖A‖⁻¹ • A)‖ ≤ 2 at hh
  rwa [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
    inv_mul_le_iff₀ hp,mul_comm] at hh

lemma value_cont (W : Weight) : Continuous (value W) := by
  refine (Metric.continuous_iff (f := value W)).mpr ?_
  intro s ε he
  refine ⟨ε^2,by positivity,fun t ht => ?_⟩
  rw [dist_eq_norm (value W t) (value W s)]
  refine lt_of_le_of_lt (b := Real.sqrt (dist t s)) ?_ ((Real.sqrt_lt' he).mpr ht)
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (Real.sqrt_nonneg _) fun u hu => ?_
  change ‖rep u t - rep u s‖ ≤ _
  rw [← dist_eq_norm]
  exact modulus u hu.le t s

def read (a : X → graph W) : X → Line := fun x => rep (a x)
def df (g : X → Y) (e : X) (x : X) := fderiv ℝ g x e

def SmoothOn (O : Set X) (g : X → Y) := ∀ x ∈ O, ContDiffAt ℝ ∞ g x

lemma SmoothOn.dir {g : X → Y} (h : SmoothOn O g) (e : X) : SmoothOn O (df g e) :=
  fun _ hx => ((h _ hx).fderiv_right (by simp)).clm_apply contDiffAt_const

lemma SmoothOn.reading (ha : SmoothOn O a) (hx : x ∈ O) (s : ℝ) :
    ContDiffAt ℝ ∞ (fun x => read a x s) x :=
  (value W s).contDiff.contDiffAt.comp _ (ha _ hx)

lemma SmoothOn.partial (ha : SmoothOn O a) (hx : x ∈ O) (e : X) :
    pd (read a) e x = read (df a e) x := by
  ext s
  have h := (value W s).hasFDerivAt.comp x ((ha _ hx).differentiableAt (by simp)).hasFDerivAt
  exact DFunLike.congr_fun h.fderiv e

lemma SmoothOn.moderate (ha : SmoothOn O a) (ho : IsOpen O) (he : EqOn U (read a) O) :
    Moderate O U := by
  intro i
  induction i generalizing a U with
  | zero =>
    intro x hx
    rw [he hx]
    obtain ⟨C,hC,hb⟩ := rep_bounded (a x)
    exact PolynomialGrowth.bounded hC hb
  | succ i ih =>
    exact fun e => ih (ha.dir e) fun x hx =>
      (pd_congr he ho e hx).trans (ha.partial hx e)

lemma read_cont (ha : SmoothOn O a) (hx : x ∈ O) (t : ℝ) :
    ContinuousAt (Function.uncurry (read a)) (x,t) :=
  ((value_cont W).continuousAt.comp continuousAt_snd).clm_apply
    ((ha _ hx).continuousAt.comp continuousAt_fst)

end Corner.NormalODE
