module
public import Resonant.NormalGap.Test

@[expose] public noncomputable section
namespace Corner.NormalGap
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
variable {V f g w φ : Line} {v : Normal} {r s t a b c h q M L R δ ε γ : ℝ}
  {n : ℕ} {j : LineJet}
open Physical Outside Compression Velocity
variable {N : ℕ} {d : Data N} {D : Set (E N)} {x y : E N} {T : Collar d}
  {u ψ : Field N} {U : Family N} {χ η : Line} {B C A c₀ l : ℝ}
variable {ρ : ℝ} {k : Line}
def mass (d : Data N) (y : E N) (f : Line) :=
  ∫ r in window d, jac d y r * f r ^ 2

def Orth (v : Normal) (d : Data N) (D : Set (E N)) (χ : Line) (h : ℝ) (y : E N)
    (f : Line) := y ∈ D → (∫ r in window d, shape v d χ h y r * halfJac d y r * f r) = 0

lemma mass_nonneg (hd : Geometry d) (hy : y ∈ d.surface) (f : Line) : 0 ≤ mass d y f :=
  win_nonneg fun _ hr => mul_nonneg (jac_pos hd hy hr).le (sq_nonneg _)

lemma rest_orth (hv : Calibrated v) (hd : Geometry d) (T : Collar d) (hl : Label d D)
    (hc : Cut χ d.r₀) (hh : 0 < h) (hψ : ClassicalField d ψ) (y : E N) :
    Orth v d D χ h y (trace d y (rest T D v χ h ψ)) := by
  intro hy
  have hi := Compression.fiber_orthogonal hv hd T hl hc hh hψ hy
  have he := extract hv hd hc hh (hl.1 hy) (rest T D v χ h ψ)
  rw [hi,compressed_eq hc hh,eq_comm,div_eq_zero_iff] at he
  exact he.resolve_right (Real.sqrt_pos.mpr (amount_pos hv hd hc hh (hl.1 hy))).ne'

lemma charge_eq (hv : Calibrated v) (hd : Geometry d) (hl : Label d D) (hy : y ∈ D)
    (hc : Cut χ d.r₀) (hk : Cut k d.r₀) (hf : Local d f) (ho : Orth v d D χ h y f) :
    (∫ t, test d y k f t * bare v d h y t) =
      ∫ t in window d, ((k t - χ t)*bare v d h y t) * (halfJac d y t * f t) := by
  have hs := hl.1 hy
  have hj := half_cont d y
  have hp := bare_cont hv hd hs h
  have hi : IntegrableOn (fun t => test d y k f t * bare v d h y t) (window d) :=
    win_int (((test_reg hd hs hk hf).continuous.mul hp).continuousOn)
  have hi' : IntegrableOn (fun t => shape v d χ h y t * halfJac d y t * f t) (window d) :=
    win_int (((shape_cont hv hc).mul hj).continuousOn.mul hf.cont)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := window d)
    (fun _ ht => by rw [(test_off hk ht).eq_of_nhds]; simp)]
  refine Eq.trans (sub_zero _).symm ?_
  rw [← ho hy,← integral_sub hi hi']
  apply setIntegral_congr_fun measurableSet_Icc
  intro t _
  dsimp only [test,localized]
  rw [shape_eq]
  ring

lemma charge (hv : Calibrated v) (hd : Geometry d) (hl : Label d D) (hy : y ∈ d.surface)
    (hc : Cut χ d.r₀) (hp : Ready v d D U χ γ ε h k) (hf : Local d f)
    (ho : Orth v d D χ h y f) (hM : 0 ≤ M) (hε : 0 ≤ ε) :
    penalty D y M * (∫ t, test d y k f t * bare v d h y t)^2 ≤ M * ε * mass d y f := by
  by_cases hy' : y ∈ D
  · rw [penalty,ite_eq_left hy',charge_eq hv hd hl hy' hc hp.cut hf ho,mul_assoc M]
    have hi := schwarz_window
      (((hp.cut.2.1.continuous.sub hc.2.1.continuous).mul (bare_cont hv hd hy h)).continuousOn
        (s := window d)) ((half_cont d y).continuousOn.mul hf.cont)
    have he : (∫ t in window d, (halfJac d y t * f t)^2) = mass d y f :=
      setIntegral_congr_fun measurableSet_Icc (fun t ht => by
        rw [mul_pow,half_sq hd hy ht])
    simp only [Pi.mul_apply,Pi.sub_apply,he] at hi
    exact mul_le_mul_of_nonneg_left (hi.trans
      (mul_le_mul_of_nonneg_right (hp.lost _ hy) (mass_nonneg hd hy f))) hM
  rw [penalty,ite_eq_right hy',zero_mul]
  exact mul_nonneg (mul_nonneg hM hε) (mass_nonneg hd hy f)


end Corner.NormalGap
