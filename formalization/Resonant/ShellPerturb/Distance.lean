module
public import Resonant.ShellPerturb.Interval

@[expose] public noncomputable section
namespace Corner.ShellPerturb
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
open Physical Nonlinear Folds Reduce Locality
variable {N i j k l n m : ℕ} {d e : Data N} {B B' : Base N} {v : Normal}
  {a b c r s t ε δ μ h C M : ℝ} {φ ψ u w p q z : Field N} {F G R U : Family N}
  {x y : E N} {J : Finset ℕ}
open Shell ShellInvariant ShellLevels RadialGround SeedEstimate
variable {χ η f g : Line} {I : ℝ} {D : Built v (0 : Field N) R} {H : Built v (seed N k I χ) U}
  {hd : Geometry ((shell N).mean p)} {hN : 2 ≤ N}
open Angular Harmonic ShellRadial
variable {S : System N h (R h) f δ} {Y W : Field N}
variable {γ ρ τ ξ β : ℝ}

variable {L K : ℝ} {τ₀ : ℕ → ℝ → ℝ} {H₀ : ℕ → ℝ}


lemma root_distance (ha : 0 < a) (hb : 0 < b) (hh : 0 < h)
    (he : |h^2*b-a| ≤ M*h^2) :
    |h-Real.sqrt a/Real.sqrt b| * b ≤ M*h := by
  let y := Real.sqrt a/Real.sqrt b
  have hy : 0 < y := by unfold y; positivity
  have hv : y^2*b = a := by
    unfold y
    rw [div_pow,Real.sq_sqrt ha.le,Real.sq_sqrt hb.le,div_mul_cancel₀ _ hb.ne']
  change |h-y| * b ≤ M*h
  apply (mul_le_mul_iff_right₀ hh).mp
  calc
    _ ≤ (h+y) * (|h-y| * b) := by gcongr; linarith
    _ = |h^2*b-a| := by
      rw [← hv,show h^2*b-y^2*b = (h+y)*((h-y)*b) by ring,abs_mul,abs_mul,
        abs_of_pos (add_pos hh hy),abs_of_pos hb]
    _ ≤ _ := he.trans_eq (by ring)

lemma interval_distance (hN : 2 ≤ N) (ha : 0 < a) (hM : 0 < M) :
    ∀ᶠ l : ℕ in atTop, ∀ h ∈ Icc (endpt a M N l) (endpt a (-M) N l),
      |h-Real.sqrt a/Real.sqrt (AngularEnergy N l)| ≤ (M*(2*Real.sqrt a))/(l:ℝ)^3 := by
  have ht : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h ∧ M*h^2 ≤ width a 1 :=
    (eventually_mem_nhdsWithin).and (by
      simpa only [pow_zero,mul_one] using little (by decide : 0 < 2) hM (width_pos ha one_pos))
  filter_upwards [eventually_ge_atTop N,(growth hN (-M)).eventually (eventually_gt_atTop 0),
    tail_interval hN ha M ht] with l hl hp he h hu
  have hh := (he h hu).1
  have h₁ := between ha hM hp hu
  have h₂ := (scales hN hl hh ha (h₁.trans (he h hu).2)).2
  have hv := (eigen_bounds hN hl).1
  have hl' : 0 < (l:ℝ) := by exact_mod_cast (show 0 < l by omega)
  have hx := root_distance ha (lt_of_lt_of_le (by positivity) hv) hh h₁
  rw [← Harmonic.energy hN,le_div_iff₀ (by positivity),pow_succ,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hv (abs_nonneg _)).trans hx) hl'.le).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h₂ hM.le)


end Corner.ShellPerturb
