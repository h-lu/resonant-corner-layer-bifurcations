module
public import Resonant.Slow.Limit
public import Resonant.Directional.Indexed

@[expose] public noncomputable section
namespace Corner.Control
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 420000
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {F G : Controls → X} {A : Controls → X →L[ℝ] Y} {U : Controls → Y}
  {a b c C K L h : ℝ} {H : ℕ → ℝ} {n i : ℕ}
  {f g : ℕ → Controls → X} {u : ℕ → Controls → Y} {T : ℕ → Controls → X →L[ℝ] Y}

def Bound (F : Controls → X) (a : ℝ) :=
  ∀ r, Box r → ‖F r‖ ≤ a ∧
    ∀ u, Box u → ∃ v, HasDerivAt (fun t => F (move r u t)) v 0 ∧ ‖v‖ ≤ a

namespace Bound

lemma nonneg (h : Bound F a) : 0 ≤ a :=
  (norm_nonneg _).trans (h 0 (by intro i; simp)).1

lemma const {x : X} (hx : ‖x‖ ≤ a) : Bound (fun _ => x) a :=
  fun _ _ => ⟨hx,fun _ _ => ⟨0,hasDerivAt_const ..,by rw [norm_zero]; exact (norm_nonneg _).trans hx⟩⟩

lemma mono (hf : Bound F a) (he : a ≤ b) : Bound F b := by
  intro r hr
  obtain ⟨h₁,h₂⟩ := hf r hr
  refine ⟨h₁.trans he,fun u hu => ?_⟩
  obtain ⟨v,hv,hb⟩ := h₂ u hu
  exact ⟨v,hv,hb.trans he⟩

lemma real {g : Controls → ℝ} : Bound g a ↔ SquareBound g a := by
  constructor
  · intro hh r hr
    obtain ⟨he,h⟩ := hh r hr
    refine ⟨by simpa using he,fun u hu => ?_⟩
    obtain ⟨v,hv,hb⟩ := h u hu
    exact ⟨hv.differentiableAt,by rw [hv.deriv]; simpa using hb⟩
  intro hh r hr
  obtain ⟨he,h⟩ := hh r hr
  refine ⟨by simpa using he,fun u hu => ?_⟩
  obtain ⟨hv,hb⟩ := h u hu
  exact ⟨_,hv.hasDerivAt,by simpa using hb⟩

lemma congr (hf : Bound F a)
    (he : ∀ r u, Box r → Box u → ∀ᶠ t in 𝓝 (0:ℝ), G (move r u t) = F (move r u t)) :
    Bound G a := by
  intro r hr
  obtain ⟨h₁,h₂⟩ := hf r hr
  have hh := (he r r hr hr).self_of_nhds
  rw [FiniteMean.move_zero] at hh
  refine ⟨hh.symm ▸ h₁,fun u hu => ?_⟩
  obtain ⟨v,hv,hb⟩ := h₂ u hu
  exact ⟨v,hv.congr_of_eventuallyEq (he r u hr hu),hb⟩

lemma add (hf : Bound F a) (hg : Bound G b) : Bound (fun r => F r + G r) (a+b) := by
  intro r hr
  obtain ⟨h₁,h₂⟩ := hf r hr
  obtain ⟨h₃,h₄⟩ := hg r hr
  refine ⟨(norm_add_le ..).trans (add_le_add h₁ h₃),fun u hu => ?_⟩
  obtain ⟨v,hv,hb⟩ := h₂ u hu
  obtain ⟨w,hw,hc⟩ := h₄ u hu
  exact ⟨_,hv.add hw,(norm_add_le ..).trans (add_le_add hb hc)⟩

lemma sub (hf : Bound F a) (hg : Bound G b) : Bound (fun r => F r - G r) (a+b) := by
  intro r hr
  obtain ⟨h₁,h₂⟩ := hf r hr
  obtain ⟨h₃,h₄⟩ := hg r hr
  refine ⟨(norm_sub_le ..).trans (add_le_add h₁ h₃),fun u hu => ?_⟩
  obtain ⟨v,hv,hb⟩ := h₂ u hu
  obtain ⟨w,hw,hc⟩ := h₄ u hu
  exact ⟨_,hv.sub hw,(norm_sub_le ..).trans (add_le_add hb hc)⟩

lemma map (hf : Bound F a) (L : X →L[ℝ] Y) :
    Bound (fun r => L (F r)) (‖L‖*a) := by
  intro r hr
  obtain ⟨h₁,h₂⟩ := hf r hr
  refine ⟨(L.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)),fun u hu => ?_⟩
  obtain ⟨v,hv,hb⟩ := h₂ u hu
  exact ⟨_,L.hasFDerivAt.comp_hasDerivAt 0 hv,(L.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left hb (norm_nonneg _))⟩

lemma app (ha : Bound A a) (hf : Bound F b) :
    Bound (fun r => A r (F r)) (2*(a*b)) := by
  have est {L : X →L[ℝ] Y} {x : X} (hL : ‖L‖ ≤ a) (hx : ‖x‖ ≤ b) :
      ‖L x‖ ≤ a*b := (L.le_opNorm _).trans (mul_le_mul hL hx (norm_nonneg _) ha.nonneg)
  intro r hr
  obtain ⟨h₁,h₂⟩ := ha r hr
  obtain ⟨h₃,h₄⟩ := hf r hr
  rw [two_mul]
  refine ⟨(est h₁ h₃).trans (le_add_of_nonneg_right (mul_nonneg ha.nonneg hf.nonneg)),fun u hu => ?_⟩
  obtain ⟨v,hv,hb⟩ := h₂ u hu
  obtain ⟨w,hw,hc⟩ := h₄ u hu
  refine ⟨_,hv.clm_apply hw,?_⟩
  rw [FiniteMean.move_zero]
  exact (norm_add_le ..).trans (add_le_add (est hb h₃) (est h₁ hc))

end Bound


end Corner.Control
