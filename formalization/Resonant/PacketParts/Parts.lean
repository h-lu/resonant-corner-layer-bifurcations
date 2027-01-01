module
public import Resonant.PacketParts.Coordinates

@[expose] public noncomputable section
namespace Corner.PacketParts
open Set Filter Topology MeasureTheory Meridian
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open Module
variable {r k n j m i p : ℕ} {v : Normal} {M : Fin r → Cylinder} {Y : Cylinder}
  {L : Levels} {ψ : Traveling} {h a b c t ε K J T S δ : ℝ} {A : Set ℝ}
  {e : Fin k → Packet r} {u w y z : Packet r} {x : E k} {f g : Wave}
  {P : Packets.System v M h} {l : Fin r} {d : ℤ} {μ : ℂ}

open PacketSpace (band)
open CenterRank (single)
variable {V W Z : Packet 1} {j₀ : ℕ} {e₀ : Fin j₀ → Packet 1}
  {y₀ : E k} {z₀ : E j₀} {q : Fin r → ℕ} {T₀ : ∀ l, Fin (q l) → Packet 1}
variable {D : ∀ l, E k →L[ℝ] E (q l)} {J : ℕ → ℝ}

structure Split (v : Normal) (M : Fin r → Cylinder) (h : ℝ) (A : Set ℝ)
    (e : Fin k → Packet r) (e₀ : ∀ l, Fin (q l) → Packet 1)
    (D : ∀ l, E k →L[ℝ] E (q l)) : Prop where
  system : Nonempty (Packets.System v M h)
  frame : MFrame v M h A e
  piece : ∀ l, MFrame v (single (M l)) h A (e₀ l)
  read : ∀ l x, packetSum (e₀ l) (D l x) = take l (packetSum e x)

lemma split (P : Packets.System v M h) (he : MFrame v M h A e)
    (hp : ∀ l, MFrame v (single (M l)) h A (T₀ l)) :
    ∃ D, Split v M h A e T₀ D := by
  choose D hd using fun l => project P he (hp l)
  exact ⟨D,⟨P⟩,he,hp,hd⟩

namespace Split
variable (H : Split v M h A e T₀ D)
include H

lemma pairing (x y : E k) : ⟪x,y⟫_ℝ = ∑ l, ⟪D l x,D l y⟫_ℝ := by
  let P := H.system.some
  rw [← PacketParts.pairing P.S H.frame,total]
  exact Finset.sum_congr rfl fun l _ => by
    rw [← H.read,← H.read,PacketParts.pairing P.S (H.piece l)]

lemma axis (l) (z : E (q l)) : ∃ x, D l x = z ∧ ∀ i, i ≠ l → D i x = 0 := by
  let P := H.system.some
  obtain ⟨x,hx⟩ := CenterBlocks.onto P H.frame
    (put_mem P (CenterBlocks.mem (PacketParts.system P l).some (H.piece l) z))
  refine ⟨x,injective P.S (H.piece l) ?_,fun i hi => injective P.S (H.piece i) ?_⟩
  · rw [H.read,hx,take_put]
    simp
  rw [H.read,hx,take_put]
  simp [hi,packetSum]

lemma coefficients (hj : ModelCoefficients v M h e x J) :
    ∃ Z : Fin r → ℕ → ℝ, (∀ l, ModelCoefficients v (single (M l)) h (T₀ l) (D l x) (Z l)) ∧
      J 3 = ∑ l, Z l 3 ∧ J 4 = ∑ l, Z l 4 := by
  obtain ⟨_,_,_,h₃,y,hy,h₄⟩ := hj
  let u := packetSum e x
  let f := packetSquare M h u
  let Z (l : Fin r) : ℕ → ℝ
    | 2 => packetForm v (single (M l)) h (take l u) (take l u)/2
    | 3 => packetPair (take l f) (take l u)/3
    | 4 => -packetPair (take l f) (take l y)/2
    | _ => 0
  refine ⟨Z,fun l => ⟨rfl,rfl,?_,?_,take l y,
    inverse H.system.some H.frame (H.piece l) (H.read l x) hy,?_⟩,?_,?_⟩
  · rw [H.read]; rfl
  · rw [H.read]; rfl
  · rw [H.read]; rfl
  · change J 3 = ∑ l, packetPair (take l f) (take l u)/3
    rw [h₃,total,Finset.sum_div]
  change J 4 = ∑ l, -packetPair (take l f) (take l y)/2
  rw [h₄,total,← Finset.sum_neg_distrib,Finset.sum_div]

end Split

end Corner.PacketParts
