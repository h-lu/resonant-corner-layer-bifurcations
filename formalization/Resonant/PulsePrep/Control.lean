module
public import Resonant.PulsePrep.Direct

@[expose] public noncomputable section
namespace Corner.PulsePrep
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Outside Annulus FiniteMean Passage Compression Velocity
variable {N : ℕ} {d : Data N} {D : Set (E N)} {v : Normal} {U V : Family N}
  {x y z : E N} {ψ f g : Field N} {χ η χ₁ χ₂ G F : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ ρ d₀ J₂ : ℝ} {Y : Set (Field N)}
  {p : Pulses N} {A₀ W : Past N} {T : Collar d} {B K M R δ : ℝ} {i k n j : ℕ}
variable {A : Frame d D ρ} {u : Field N} {P : Coeff N} {α β : ℝ}

lemma direct_sup (hd : Geometry d) (hl : Label d D) (A : Frame d D ρ)
    (hr : Radii d χ₁ χ₂ α β) (hh : 0 < h) (hh' : h ≤ 1) (ht : β*h < ρ)
    (hc : 0 ≤ C) (hp : ∀ t, |profile v χ₁ t| ≤ C) (hK : 0 ≤ K)
    (he : ∀ y ∈ D, ∀ t, |width d h y*t| ≤ ρ →
      |direct A χ₁ U h s (d.atR y (width d h y*t)) - profile v χ₁ t| ≤ h*K) :
    SupLE d (direct A χ₁ U h s) (C+K) := by
  intro x _
  by_cases hx : x ∈ d.tube D (Icc (α*h) (β*h))
  · obtain ⟨y,hy,r,h₁,rfl⟩ := hx
    have hw := width_pos hd hh (hl.1 hy)
    have h₂ : |r| ≤ ρ := (abs_of_pos ((mul_pos hr.pos hh).trans_le h₁.1)).trans_le
      (h₁.2.trans ht.le)
    let t := r / width d h y
    have h₃ := he y hy t (by rwa [mul_div_cancel₀ _ hw.ne'])
    rw [show width d h y * t = r from mul_div_cancel₀ _ hw.ne'] at h₃
    linarith only [h₃,hp t,abs_sub_abs_le_abs_sub (direct A χ₁ U h s (d.atR y r)) (profile v χ₁ t),
      mul_le_of_le_one_left hK hh']
  rw [direct,(A.both_off hl hr hh hx 1).1,mul_zero,abs_zero]
  positivity

lemma small (hρ : 0 < ρ) (β : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), h ≤ 1 ∧ β*h < ρ ∧ h*β ≤ Real.sqrt h := by
  have h₀ : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht : Tendsto (fun h => β*h) (𝓝[>] (0:ℝ)) (𝓝 0) := by simpa using h₀.const_mul β
  have hk : Tendsto (fun h => h*β^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by simpa using h₀.mul_const (β^2)
  filter_upwards [self_mem_nhdsWithin,h₀.eventually (gt_mem_nhds zero_lt_one),
    ht.eventually (gt_mem_nhds hρ),hk.eventually (gt_mem_nhds zero_lt_one)] with h hh h₁ h₂ h₃
  have hp : 0 < h := hh
  refine ⟨le_of_lt h₁,h₂,le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)⟩
  rw [Real.sq_sqrt hp.le,mul_pow,sq,mul_assoc]
  exact mul_le_of_le_one_right hp.le (le_of_lt h₃)

lemma direct_matches (hv : Calibrated v) (hd : Geometry d) (hl : Label d D)
    (A : Frame d D ρ) (hu : Reference v d D U) (ht : PulseTests v χ₁ χ₂ d₀ J₂) :
    ∃ C, (∀ t, |profile v χ₁ t| ≤ C) ∧
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s, |s| ≤ h → Matches d D (profile v χ₁) ρ C h (direct A χ₁ U h s) := by
  obtain ⟨α,β,hr⟩ := radii hd (χ₁ := χ₁) (χ₂ := χ₂) (fun χ h =>
    ⟨(ht.1 χ h).2.1,(ht.1 χ h).2.2.1⟩)
  have hc := ht.1 χ₁ (by simp)
  obtain ⟨K,hK⟩ := hc.2.1.exists_bound_of_continuous hc.1.continuous
  have hk : ∀ t, |χ₁ t| ≤ K := hK
  have h₀ := (abs_nonneg _).trans (hk 0)
  obtain ⟨C,hC⟩ := (show HasCompactSupport (profile v χ₁) from hc.2.1.mul_left
    ).exists_bound_of_continuous (profile_mean hv ht).1
  have hp : ∀ t, |profile v χ₁ t| ≤ C := hC
  have hc' := (abs_nonneg _).trans (hp 0)
  obtain ⟨P,he⟩ := hu.2.2.2.1
  obtain ⟨B,hb⟩ := scales hd
  obtain ⟨M,hm,hj⟩ := Velocity.jets he
  let R := factor B M β K
  have hR : 0 ≤ R := by unfold R factor; positivity
  refine ⟨C+R,fun t => (hp t).trans (le_add_of_nonneg_right hR),?_⟩
  filter_upwards [self_mem_nhdsWithin,small A.inner.start β,hj,Zoom.smoothN hu.1]
    with h hh hs hj hw s hs'
  have hh' : 0 < h := hh
  have hf := fun y (hy : y ∈ D) t (he' : |width d h y*t| ≤ ρ) =>
    point_bound hd hl A he hy hh' he' hs' hb hj hr hk hs.2.2
  refine ⟨?_,direct_sup hd hl A hr hh' hs.1 hs.2.1 hc' hp hR hf,fun y hy t he' =>
    (hf y hy t he').trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hc') hh'.le)⟩
  have hz : ContinuousOn (Z d U h) d.closed :=
    (continuousOn_const.mul ((Counting.cont hw.1).sub (fun x hx =>
      (hd.mean_smooth x hx).continuousAt.continuousWithinAt))).div_const _
  exact (continuousOn_const.sub hz).mul
    (A.first_reg hd hl hc.1 (fun _ _ => contDiffAt_const) h).continuous.continuousOn


end Corner.PulsePrep
