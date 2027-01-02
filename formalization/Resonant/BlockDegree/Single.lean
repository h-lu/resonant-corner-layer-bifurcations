module
public import Resonant.BlockDegree.Product
public import Resonant.BandRank.Reduction

@[expose] public noncomputable section
namespace Corner.BlockDegree
open Set Filter Topology Metric 
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 460000
open BallZero PacketParts
open CenterRank (single)
variable {k n m j r : ℕ} {x y : E k} {a b c h t ε K J T S : ℝ}
  {q : Fin r → ℕ} {D : ∀ l, E k →L[ℝ] E (q l)}
  {v : Normal} {M : Fin r → Cylinder} {A : Set ℝ}
  {e : Fin k → Packet r} {e₀ : ∀ l, Fin (q l) → Packet 1}
  {Φ : E k → ℝ} {F : ∀ l, E (q l) → ℝ} {l : Fin r}
open BandRank (box Models Minimum)
open Away (Regime)
variable {ι : Type} {R : Regime ι} {Y : Cylinder} {L₀ : Fin r → Levels} {ψ₀ : Fin r → Traveling}

structure Works (v : Normal) (Y : Cylinder) (h : ℝ) (A : Set ℝ)
    (e : Fin k → Packet 1) (Φ : E k → ℝ) (ε : ℝ) : Prop where
  basis : MFrame v (single Y) h A e
  field : Alive Φ (h^(9:ℝ))
  error : ∀ x : E k, ‖x‖ ≤ 1 → ∀ j : ℕ → ℝ, ModelCoefficients v (single Y) h e x j →
    |j 3| ≤ ε ∧ |j 4 - Φ x| ≤ ε

def Ready (v : Normal) (Y : Cylinder) (h : ℝ) (A : Set ℝ) (ε : ℝ) :=
  ∃ k, ∃ e : Fin k → Packet 1, ∃ Φ, Works v Y h A e Φ ε

lemma quad (P : Packets.System v M h) (he : MFrame v M h A e)
    (ha : ∀ a ∈ A, ∀ u, MMode v M h a u → |a| ≤ ε)
    (hp : 0 ≤ ε) (hx : ‖x‖ ≤ 1) {j : ℕ → ℝ} (hj : ModelCoefficients v M h e x j) :
    |j 2| ≤ ε := by
  have hu := CenterBlocks.diagonal (c := 0) (a := ε) P he
    (fun a hb u hu => by rw [sub_zero]; exact ha a hb u hu) x
  rw [zero_mul,sub_zero] at hu
  rw [hj.2.2.1,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [mul_le_of_le_one_right hp (pow_le_one₀ (norm_nonneg _) hx (n:=2))]

lemma fit (P : Packets.System v M h) (he : MFrame v M h A e) (hh : 0 < h)
    (ha : ∀ a ∈ A, ∀ u, MMode v M h a u → |a| ≤ ε) (hp : 0 ≤ ε)
    (hs : ∀ l, Ready v (M l) h A b)
    (hd : h^(10:ℝ) ≤ h^(9:ℝ) * (1 / (r+1:ℝ))^3) (hb : r*b ≤ ε) :
    StaticRoot.Fits v M h e 10 ε := by
  choose q e₀ F H using hs
  obtain ⟨D,G⟩ := PacketParts.split P he (fun l => (H l).basis)
  have hg := (product G (fun l => (H l).field) (Real.rpow_pos_of_pos hh _)).strong
  refine ⟨potential D F,⟨hg.toFourth,hg.degree,fun x hx => hd.trans (hg.lower x hx)⟩,
    fun x hx j hj => ⟨quad P he ha hp hx hj,?_⟩⟩
  obtain ⟨Z,hZ,h₃,h₄⟩ := G.coefficients hj
  have E l := (H l).error (D l x) ((bound G _ _).trans hx) _ (hZ l)
  have sum (f : Fin r → ℝ) (hf : ∀ l, |f l| ≤ b) : |∑ l, f l| ≤ ε := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    exact (Finset.sum_le_sum (fun l _ => hf l)).trans (by simpa using hb)
  rw [h₃,h₄,potential,← Finset.sum_sub_distrib]
  exact ⟨sum _ fun l => (E l).1,sum _ fun l => (E l).2⟩

end Corner.BlockDegree
