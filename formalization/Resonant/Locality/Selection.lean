module
public import Resonant.Locality.Gap

@[expose] public noncomputable section
namespace Corner.Locality
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Nonlinear Folds Reduce Away
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {B B' : Base N} {x y z : E N} {D Ω T : Set (E N)} {U V F G : Family N}
  {v : Normal} {u w f g φ ψ : Field N} {i j k n : ℕ} {a b c h r s t : ℝ}
  {ι : Type} {R : Regime ι} {S : Set ℝ} {α β : ι → ℝ} {Y W : ι → Field N} {p q : ι → X B}


structure Selected (d : Data N) (h : ℝ) (u : Field N) (a L : ℝ) (i : ℕ) (b : ℝ) : Prop where
  low : b ≤ a
  ord : Ordered d h u i b
  simple : Count d h u {b} 1
  gap : IndexGap d h u i b (h^L/2)

structure Both (d e : Data N) (h : ℝ) (u w : Field N) (a L : ℝ) (i : ℕ) (b c : ℝ) : Prop where
  left : Selected d h u a L i b
  right : Selected e h w a L i c
  close : |b-c| ≤ h^L/4

variable {L : ℝ}

lemma Both.symm (h₀ : Both d e h u w a L i b c) : Both e d h w u a L i c b :=
  ⟨h₀.right,h₀.left,by rw [abs_sub_comm]; exact h₀.close⟩

lemma select (A : Resolution B h (F h)) (A' : Resolution B' h (G h))
    (hs : Nearby B B' F G h a s) (hr : h^L ≤ a/2) (ht : s ≤ h^L/4)
    (ho : Ordered B.d h (F h) i b) (ho' : Ordered B'.d h (G h) i c)
    (hl : min b c ≤ a/2) (he : SeparatedAt B.d h (F h) b L) :
    Both B.d B'.d h (F h) (G h) a L i b c := by
  have hp := Real.rpow_pos_of_pos A.pos L
  have hh := hs _ _ _ ho ho' (hl.trans (by linarith))
  have hb : b ≤ a := by
    rcases min_le_iff.mp hl with h|h <;> linarith [(abs_le.mp hh).2]
  have hc : c ≤ 3*a/4 := by
    rcases min_le_iff.mp hl with h|h <;> linarith [(abs_le.mp hh).1]
  have g := IndexGap.of_separated A ho he
  have g' := hs.gap A A' ho ho' g hc hr ht
  exact ⟨⟨hb,ho,he.1,g.weaken (half_le_self hp.le)⟩,
    ⟨by linarith,ho',g'.count A' ho' (half_pos hp),g'⟩,hh.trans ht⟩

lemma Bridge.select (H : Bridge v B B' D U V F G S a) (hS : Along R S)
    (ha : a ≤ 1/2) (hL : 0 < L) :
    ∀ᶠ m in R.l, ∀ i b c, Ordered B.d (R.h m) (F (R.h m)) i b →
      Ordered B'.d (R.h m) (G (R.h m)) i c → min b c ≤ a/2 →
      (SeparatedAt B.d (R.h m) (F (R.h m)) b L ∨ SeparatedAt B'.d (R.h m) (G (R.h m)) c L) →
      Both B.d B'.d (R.h m) (F (R.h m)) (G (R.h m)) a L i b c := by
  filter_upwards [H.nearby hS ha (L+1),H.left.regular hS,H.right.regular hS,
    R.pos,(R.rpow hL).eventually (Iic_mem_nhds (half_pos H.left.pos)),R.zero.eventually
      (Iic_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with m he h₁ h₂ hp hr hh i b c ho ho' hl hg
  obtain ⟨A⟩ := resolution B hp h₁.1
  obtain ⟨A'⟩ := resolution B' hp h₂.1
  have ht : R.h m^(L+1) ≤ R.h m^L/4 := by
    rw [Real.rpow_add_one hp.ne',div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  rcases hg with h|h
  · exact Locality.select A A' he hr ht ho ho' hl h
  exact (Locality.select A' A he.symm hr ht ho' ho (by rwa [min_comm]) h).symm

end Corner.Locality
