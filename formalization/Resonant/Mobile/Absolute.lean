module
public import Resonant.Mobile.Scale

@[expose] public noncomputable section
namespace Corner.Mobile
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 400000
variable {N : ℕ} {d e : Data N} {x y z : E N}
  {D Ω T : Set (E N)} {S : Set (Data N)} {U V : Refs N}
  {v : Normal} {u w f g φ ψ p q : Field N} {i j k n : ℕ} {a b c h r s t L K ε : ℝ}
  {Y : Directions N} {A : Corner.Jets N} {χ χb δ : Line} {Φ Ψ : E N → E N}
open Physical Outside Locality Nonlinear Folds Reduce
variable {B B' : Base N} {F G : Family N} {C M : ℝ}

lemma in_core (hF : Counting.Lower d F c C h) (hx : x ∈ d.closed)
    (ha : Z d F h x ≤ 1) : x ∈ Counting.core d ((1+C)/c) h := by
  refine ⟨hx,?_⟩
  have hi := (hF.low x hx).trans ha
  rw [weight] at hi
  rw [← div_le_iff₀ hF.pos,le_div_iff₀ hF.small]
  linarith [hF.small]

lemma Sheet.absolute (H : Sheet v S U) (hδ : Flat δ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ d ∈ S, ∀ D, Label d D → ∀ F : Family N,
      Chosen d (U d D) h δ (F h) → ∀ a ≤ 1, ∀ u, Mode d h (F h) a u →
        SupLE d u (2 / (h^(3*N)*Real.sqrt (omega N))) := by
  obtain ⟨c,hc,C,hC,h⟩ := H.lower hδ
  obtain ⟨r,hr,h₁⟩ := neighborhood H.smooth (show 0 < (1+C)/c by positivity)
  obtain ⟨M,_,h₂⟩ := H.scaled hδ
  filter_upwards [h,h₁,h₂,H.regular,small_product (2*M) one_pos,small_product 2 hr,
    small_product (Zoom.lip N 1) (by norm_num : 0 < (1:ℝ)/2),Ioo_mem_nhdsGT one_pos]
      with t ht h₁ h₂ hr' h₃ h₄ h₅ hp d hd D hD F hf a ha u hu
  have H₀ := ht _ hd _ hD F hf
  have H₁ := h₂ _ hd _ hD F hf
  refine maximum (B := ⟨d,H₀.geom⟩) (F := F) hp h₅
    (hf.reg H₀.geom (hr' _ hd _ hD).1).1 hu (H₁.2 a ha ⟨_,hu⟩) H₁.1 h₃ (fun x hx hz => ?_)
  have h₆ : t^3+t^2 ≤ r := by
    linarith [pow_le_of_le_one hp.1.le hp.2.le (by decide : 3 ≠ 0),
      pow_le_of_le_one hp.1.le hp.2.le (by decide : 2 ≠ 0)]
  exact (closedBall_subset_closedBall h₆).trans (h₁ d hd _ (in_core H₀ hx (hz.trans ha)))


end Corner.Mobile
