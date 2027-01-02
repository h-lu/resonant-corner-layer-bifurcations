module
public import Resonant.PacketParts.Insert
public import Resonant.CenterBlocks.Tests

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

lemma put_mode (P : Packets.System v M h) (hV : MMode v (single (M l)) h a V) :
    MMode v M h a (put l V) := by
  have hr := put_real hV.1
  refine ⟨hr,?_,fun w hw => ?_⟩
  · rw [put_pair,take_put]; simpa using hV.2.1
  rw [PacketFrame.form_swap P hw hr, put_form,
    PacketFrame.form_swap (system P l).some hV.1 (take_real hw l),
    hV.2.2 _ (take_real hw l),pair_put]

lemma put_mem (P : Packets.System v M h) (hV : V ∈ band v (single (M l)) h A) :
    put l V ∈ band v M h A := by
  induction hV using Submodule.span_induction with
  | mem V hV =>
    obtain ⟨_,ha,ht⟩ := hV
    exact PacketSpace.mem ha (put_mode P ht)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ hi hj => rw [map_add]; exact Submodule.add_mem _ hi hj
  | smul _ _ _ hi => rw [map_smul]; exact Submodule.smul_mem _ _ hi

lemma take_mem (P : Packets.System v M h) (hu : u ∈ band v M h A) (l : Fin r) :
    take l u ∈ band v (single (M l)) h A := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨a,hb,ht⟩ := hu
    apply PacketSpace.weak_mem (system P l).some hb (take_real ht.1 l)
    intro V hV
    rw [← put_form v M h l,ht.2.2 _ (put_real hV),put_pair]
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ hi hj => rw [map_add]; exact Submodule.add_mem _ hi hj
  | smul _ _ _ hi => rw [map_smul]; exact Submodule.smul_mem _ _ hi

lemma take_perp (P : Packets.System v M h) (he : MFrame v M h A e)
    (h₀ : MFrame v (single (M l)) h A e₀)
    (hw : RealPacket M w) (hp : MPerp e w) :
    MPerp e₀ (take l w) := by
  intro j
  rw [← put_pair]
  exact CenterBlocks.zero P he (put_mem P (CenterBlocks.column (system P l).some h₀ j)) hw hp

lemma put_perp (P : Packets.System v M h) (he : MFrame v M h A e)
    (h₀ : MFrame v (single (M l)) h A e₀)
    (hw : RealPacket (single (M l)) W) (hp : MPerp e₀ W) :
    MPerp e (put l W) := by
  intro j
  rw [pair_put]
  exact CenterBlocks.zero (system P l).some h₀ (take_mem P (CenterBlocks.column P he j) l) hw hp

lemma square (M : Fin r → Cylinder) (h : ℝ) (l : Fin r) (u : Packet r) :
    packetSquare (single (M l)) h (take l u) = take l (packetSquare M h u) := rfl

lemma inverse (P : Packets.System v M h) (he : MFrame v M h A e)
    (h₀ : MFrame v (single (M l)) h A e₀)
    (hx : packetSum e₀ z₀ = take l (packetSum e x))
    (hy : ModelInverseSquare v M h e x y) :
    ModelInverseSquare v (single (M l)) h e₀ z₀ (take l y) := by
  refine ⟨take_real hy.1 _,take_perp P he h₀ hy.1 hy.2.1,fun W hw hp => ?_⟩
  rw [hx,square,← put_form v M h l,← put_pair,hy.2.2 _ (put_real hw) (put_perp P he h₀ hw hp)]

end Corner.PacketParts
