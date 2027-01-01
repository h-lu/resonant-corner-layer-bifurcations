module
public import Resonant.Prescription.Means
public import Resonant.Prescription.Knots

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

def Levels (P : Chart N) (c η δ t : ℝ) : Set ℝ :=
  {μ | ∃ x, root c η δ t x ∧ P.level t x = μ}

lemma levels_subset (hd : Geometry d) (hg : Same d g₁ g₂)
    (h₁ : Diagram (d.mean g₁) D B M θ H r c η δ a ε n P)
    (h₂ : Diagram (d.mean g₂) D B M θ H r c' η' δ a ε n P')
    (ht : |t| ≤ r) :
    Levels P c η δ t ⊆ Levels P' c' η' δ t := by
  obtain ⟨_,_,_,_,hl,hv⟩ := h₁.2.1 t ht
  obtain ⟨_,_,_,_,hl',hv'⟩ := h₂.2.1 t ht
  rintro μ ⟨x,hx,rfl⟩
  obtain ⟨y,⟨hy,hu⟩,_⟩ := hl'.2 _ (layer_mean hd hg (hl.1 x hx))
  exact ⟨y,hy,(nearest_mean (d := d) hg hu (hv x hx).2.1 (hv' y hy).2.1).symm⟩

lemma wide (hp : 0 < P.coeff t) (hr : 0 < rad c η δ t) :
    0 < P.split c η δ t := by
  have h : 0 < Real.sqrt (rad c η δ t) := Real.sqrt_pos.mpr hr
  simp only [Chart.split,Chart.level,add_sub_add_left_eq_sub,← mul_sub]
  exact mul_pos (mul_pos two_pos (Real.sqrt_pos.mpr hp)) (sub_pos.mpr (neg_lt_self h))

lemma level_diameter (hx : x ∈ Levels P c η δ t) (hy : y ∈ Levels P c η δ t) :
    x-y ≤ P.split c η δ t := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  have h₁ := le_trans (le_abs_self u) (show |u| ≤ Real.sqrt (rad c η δ t) by rw [← hu,Real.sqrt_sq_eq_abs])
  have h₂ : -(Real.sqrt (rad c η δ t)) ≤ v := by
    rw [← hv,Real.sqrt_sq_eq_abs]
    exact neg_abs_le v
  have h : 0 ≤ 2 * Real.sqrt (P.coeff t) := by positivity
  exact sub_le_sub (add_le_add_right (mul_le_mul_of_nonneg_left h₁ h) _)
    (add_le_add_right (mul_le_mul_of_nonneg_left h₂ h) _)

lemma split_mono (hl : Levels P c η δ t ⊆ Levels P' c' η' δ t)
    (hr : 0 ≤ rad c η δ t) : P.split c η δ t ≤ P'.split c' η' δ t :=
  level_diameter (hl ⟨_,Real.sq_sqrt hr,rfl⟩) (hl ⟨_,by rw [root,neg_sq,Real.sq_sqrt hr],rfl⟩)


lemma zero_split (hr : rad c η δ t ≤ 0) (P : Chart N) : P.split c η δ t = 0 := by
  simp [Chart.split,Real.sqrt_eq_zero_of_nonpos hr]

lemma split_directed (hl : Levels P c η δ t ⊆ Levels P' c' η' δ t)
    (hp : 0 < P'.coeff t) : P.split c η δ t ≤ P'.split c' η' δ t := by
  rcases le_total 0 (rad c η δ t) with h|h
  · exact split_mono hl h
  rw [zero_split h]
  rcases lt_or_ge 0 (rad c' η' δ t) with h'|h'
  · exact (wide hp h').le
  exact (zero_split h' _).ge

theorem observable (hd : Geometry d) (hg : Same d g₁ g₂)
    (h₁ : Diagram (d.mean g₁) D B M θ H r c η δ a ε n P)
    (h₂ : Diagram (d.mean g₂) D B M θ H r c' η' δ a ε n P')
    (ht : |t| ≤ r) :
    P.split c η δ t = P'.split c' η' δ t ∧
    (rad c η δ t ≤ 0 ↔ rad c' η' δ t ≤ 0) := by
  have h := (h₁.2.1 t ht).2.2.1
  have h' := (h₂.2.1 t ht).2.2.1
  have he := le_antisymm (split_directed (levels_subset hd hg h₁ h₂ ht) h')
    (split_directed (levels_subset hd (EqOn.symm hg) h₂ h₁ ht) h)
  refine ⟨he,⟨fun hx => le_of_not_gt fun hy => ?_,fun hy => le_of_not_gt fun hx => ?_⟩⟩
  · exact (wide h' hy).ne ((zero_split hx _).symm.trans he)
  exact (wide h hx).ne ((zero_split hy _).symm.trans he.symm)

end Corner.Prescription
