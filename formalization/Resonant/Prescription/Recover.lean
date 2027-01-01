module
public import Resonant.Prescription.Observable

@[expose] public noncomputable section
namespace Corner.Prescription
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 550000
open scoped ContDiff
open MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace
variable {N : ℕ} {d : Data N} {D : Set (E N)} {p : Pulses N}
  {i j n k M : ℕ} {a b c ρ r s t x y z H δ η ε L A B R T K θ σ : ℝ}
  {v : Normal} {U V : Family N} {f g m w : Line} {χ : ScalarChart N} {P : Chart N}
  {ι : Type} {l : Filter ι}

variable {P' : Chart N} {c' η' : ℝ} {g₁ g₂ : Field N}

lemma nonpositive_rad (hδ : 0 < δ) (hη : 0 ≤ η) : rad c η δ t ≤ 0 ↔ t ∈ Icc (low c η δ) (high c η δ) := by
  rw [rad_mul hη,mul_nonpos_iff,Set.mem_Icc]
  constructor
  · rintro (⟨hl,hh⟩ | ⟨hl,hh⟩)
    · exact ⟨sub_nonneg.mp hl,sub_nonpos.mp hh⟩
    have hw : low c η δ ≤ high c η δ := by
      have hp : 0 ≤ width δ η := by unfold width; positivity
      unfold high low
      linarith
    constructor <;> linarith
  intro h
  exact .inl ⟨sub_nonneg.mpr h.1,sub_nonpos.mpr h.2⟩

lemma sign_transfer (h : Schedule r c η δ) (h' : Schedule r c' η' δ)
    (he : ∀ t, |t| ≤ r → (rad c η δ t ≤ 0 ↔ rad c' η' δ t ≤ 0))
    (hη : 0 ≤ η) : 0 ≤ η' := by
  by_contra! hn
  have hz : rad c η δ (c*δ) ≤ 0 := by
    rw [rad,sub_self,zero_pow (by decide : 2 ≠ 0),zero_sub]
    exact neg_nonpos.mpr (mul_nonneg hη (sq_nonneg _))
  exact (rad_pos hn h'.pos c' _).not_ge ((he _ h.center_lt.le).mp hz)


lemma nonnegative_unique (h : Schedule r c η δ) (h' : Schedule r c' η' δ)
    (he : ∀ t, |t| ≤ r → (rad c η δ t ≤ 0 ↔ rad c' η' δ t ≤ 0))
    (hη : 0 ≤ η) (hη' : 0 ≤ η') : c = c' ∧ η = η' := by
  have hm (t) (ht : |t| ≤ r) : t ∈ Icc (low c η δ) (high c η δ) ↔
      t ∈ Icc (low c' η' δ) (high c' η' δ) := by
    rw [← nonpositive_rad h.pos hη,← nonpositive_rad h.pos hη']
    exact he _ ht
  have h₁ : low c η δ ≤ high c η δ := by unfold low high; linarith only [h.nonneg]
  have h₂ : low c' η' δ ≤ high c' η' δ := by unfold low high; linarith only [h'.nonneg]
  have hl := le_antisymm (((hm _ h'.left.le).mpr (left_mem_Icc.mpr h₂)).1)
    (((hm _ h.left.le).mp (left_mem_Icc.mpr h₁)).1)
  have hu := le_antisymm (((hm _ h.right.le).mp (right_mem_Icc.mpr h₁)).2)
    (((hm _ h'.right.le).mpr (right_mem_Icc.mpr h₂)).2)
  unfold low at hl
  unfold high at hu
  have hw : width δ η = width δ η' := by linarith
  refine ⟨mul_right_cancel₀ h.pos.ne' (by linarith),mul_right_cancel₀ (pow_ne_zero 2 h.pos.ne') ?_⟩
  rw [← width_sq hη,← width_sq hη',hw]

lemma negative_unique (h : Schedule r c η δ) (h' : Schedule r c' η' δ)
    (ha : 0 < a) (h₁ : Separation P H r c η δ a) (h₂ : Separation P' H r c' η' δ a)
    (he : ∀ t, |t| ≤ r → P.split c η δ t = P'.split c' η' δ t)
    (hη : η < 0) (hη' : η' < 0) : c = c' ∧ η = η' := by
  have hc : c*δ = c'*δ := by
    by_contra! hn
    have hl := (h₁.2.1 _ h'.center_lt.le).2 hn.symm
    rw [he _ h.center_lt.le,he _ h'.center_lt.le] at hl
    exact (h₂.2.1 _ h.center_lt.le).2 hn |>.not_ge hl.le
  have hp := h.pos
  have hw := he _ h.center_lt.le
  rw [h₁.1,hc,h₂.1,mul_right_inj' (by positivity : 4*a*δ ≠ 0)] at hw
  refine ⟨mul_right_cancel₀ hp.ne' hc,neg_injective ?_⟩
  rw [← Real.sq_sqrt (neg_pos.mpr hη).le,← Real.sq_sqrt (neg_pos.mpr hη').le,hw]

theorem recover (hd : Geometry d) (hg : Same d g₁ g₂)
    (h₁ : Diagram (d.mean g₁) D B M θ H r c η δ a ε n P)
    (h₂ : Diagram (d.mean g₂) D B M θ H r c' η' δ a ε n P')
    (h : Schedule r c η δ) (h' : Schedule r c' η' δ) (ha : 0 < a) :
    c = c' ∧ η = η' := by
  have he (t) (ht : |t| ≤ r) := (observable hd hg h₁ h₂ ht).2
  rcases lt_or_ge η 0 with hn|hn
  · have hn' : η' < 0 := by
      by_contra! hh
      exact hn.not_ge (sign_transfer h' h (fun t ht => (he t ht).symm) hh)
    exact negative_unique h h' ha (h₁.2.2.1 hn) (h₂.2.2.1 hn')
      (fun _ ht => (observable hd hg h₁ h₂ ht).1) hn hn'
  exact nonnegative_unique h h' he hn (sign_transfer h h' he hn)

end Corner.Prescription
