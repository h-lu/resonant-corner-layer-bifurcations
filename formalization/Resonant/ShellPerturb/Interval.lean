module
public import Resonant.ShellPerturb.Endpoint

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


lemma between (ha : 0 < a) (hK : 0 < K) (hl : 0 < eigen N l + -K)
    (hh : h ∈ Icc (endpt a K N l) (endpt a (-K) N l)) :
    |h^2 * eigen N l - a| ≤ K*h^2 := by
  have ht : 0 < eigen N l + K := by linarith
  have hp : 0 < endpt a K N l := div_pos (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr ht)
  have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hh.1 2) ht.le
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hp.le.trans hh.1) hh.2 2) hl.le
  rw [endpt_mul ha ht] at h₁
  rw [endpt_mul ha hl] at h₂
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma tail_interval (hN : 2 ≤ N) (ha : 0 < a) (K : ℝ)
    {P : ℝ → Prop} (hp : ∀ᶠ h in 𝓝[>] (0:ℝ), P h) :
    ∀ᶠ l : ℕ in atTop, ∀ h ∈ Icc (endpt a K N l) (endpt a (-K) N l), P h := by
  obtain ⟨r,hr,ht⟩ := (nhdsGT_basis 0).mem_iff.mp hp
  filter_upwards [(endpt_down hN ha K).eventually self_mem_nhdsWithin,
    (endpt_down hN ha (-K)).eventually (Ioo_mem_nhdsGT hr)] with l hl hu h hh
  exact ht (show h ∈ Ioo 0 r from ⟨lt_of_lt_of_le hl hh.1,hh.2.trans_lt hu.2⟩)

lemma root (ha : 0 < a) (hM : 0 < M) (hl : 0 < eigen N l + -M)
    (hf : ContinuousOn g (Icc (endpt a M N l) (endpt a (-M) N l)))
    (he : ∀ h ∈ Icc (endpt a M N l) (endpt a (-M) N l),
      |g h - (h^2*eigen N l-a)| ≤ M*h^2) :
    ∃ h ∈ Icc (endpt a M N l) (endpt a (-M) N l), g h = 0 := by
  have ht := lower_upper a hM hl
  apply intermediate_value_Icc ht hf
  have h₁ := (abs_le.mp (he _ (left_mem_Icc.mpr ht))).2
  have h₂ := (abs_le.mp (he _ (right_mem_Icc.mpr ht))).1
  exact ⟨by linarith only [h₁,endpt_mul ha (show 0 < eigen N l+M by linarith)],
    by linarith only [h₂,endpt_mul ha hl]⟩

lemma roots (hN : 2 ≤ N) (hv : Calibrated v) (hr : 0 < ρ) (hM : 0 < M)
    (hε : 0 < ε) (ht : ∀ l, ContinuousOn (τ₀ l) (Ioo 0 ε))
    (he : Crosses v p U R k τ₀ ρ M L c) :
    ∀ᶠ l in atTop, ∃ h ∈ Icc (endpt v.a M N l) (endpt v.a (-M) N l),
      Hit p U R k l h L c := by
  have ha := hv.2.2.2.2.1
  have hz : ∀ᶠ h in 𝓝[>] (0:ℝ), M*h^2 ≤ ρ := by
    simpa only [pow_zero,mul_one] using little (by decide : 0 < 2) hM hr
  filter_upwards [eventually_ge_atTop N,(growth hN (-M)).eventually (eventually_gt_atTop 0),
    tail_interval hN ha M (show ∀ᶠ h in 𝓝[>] (0:ℝ), h ∈ Ioo 0 ε from Ioo_mem_nhdsGT hε),
    tail_interval hN ha M (he.and hz)] with l hl hp hi hh
  have hb (h) (hu : h ∈ Icc (endpt v.a M N l) (endpt v.a (-M) N l)) :
      Zone v N l ρ h := ⟨hl,(between ha hM hp hu).trans (hh _ hu).2⟩
  obtain ⟨h,hu,hv⟩ := root ha hM hp ((ht l).mono (fun _ => hi _))
    (fun h hu => ((hh _ hu).1 l (hb _ hu)).1)
  exact ⟨h,hu,((hh _ hu).1 l (hb _ hu)).2 hv⟩


end Corner.ShellPerturb
