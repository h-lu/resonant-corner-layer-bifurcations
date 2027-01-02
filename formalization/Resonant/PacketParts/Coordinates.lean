module
public import Resonant.PacketParts.Band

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

def sumMap (e : Fin k → Packet r) : E k →ₗ[ℝ] Packet r where
  toFun := packetSum e
  map_add' x y := by simp only [packetSum,PiLp.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [packetSum,PiLp.smul_apply,smul_assoc,Finset.smul_sum,RingHom.id_apply]

lemma injective (S : Scale) (he : MFrame v M h A e) :
    Function.Injective (packetSum e) := by
  intro x y hx
  ext j
  exact (Packets.frame_coord he x j S).symm.trans
    (hx ▸ Packets.frame_coord he y j S)

lemma pairing (S : Scale) (he : MFrame v M h A e) (x y : E k) :
    packetPair (packetSum e x) (packetSum e y) = ⟪x,y⟫_ℝ := by
  rw [Packets.pair_coord he _ _ S,PiLp.inner_apply]
  simp [RCLike.inner_apply,mul_comm]

lemma project (P : Packets.System v M h) (he : MFrame v M h A e)
    (h₀ : MFrame v (single (M l)) h A e₀) :
    ∃ T : E k →L[ℝ] E j₀, ∀ x, packetSum e₀ (T x) = take l (packetSum e x) := by
  choose p hp using fun x => CenterBlocks.onto (system P l).some h₀
    (take_mem P (CenterBlocks.mem P he x) l)
  have hi := injective P.S h₀
  have hadd (x y) : p (x + y) = p x + p y := by
    apply hi
    rw [hp,show packetSum e (x+y) = _ from (sumMap e).map_add x y,
      show packetSum e₀ (p x+p y) = _ from (sumMap e₀).map_add _ _]
    change take l (packetSum e x + packetSum e y) = packetSum e₀ (p x) + packetSum e₀ (p y)
    rw [map_add,hp,hp]
  have hsmul (a : ℝ) (x) : p (a • x) = a • p x := by
    apply hi
    rw [hp,show packetSum e (a • x) = _ from (sumMap e).map_smul a x,
      show packetSum e₀ (a • p x) = _ from (sumMap e₀).map_smul _ _]
    change take l (a • packetSum e x) = a • packetSum e₀ (p x)
    rw [map_smul,hp]
  let G : E k →ₗ[ℝ] E j₀ := {toFun := p, map_add' := hadd, map_smul' := hsmul}
  exact ⟨G.toContinuousLinearMap,hp⟩

lemma total (u w : Packet r) :
    packetPair u w = ∑ l, packetPair (take l u) (take l w) := by
  simp [packetPair,take]

end Corner.PacketParts
