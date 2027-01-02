module
public import Resonant.BandRank.Rank
public import Resonant.CenterBlocks.Quadratic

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

def take (l : Fin r) : Packet r →ₗ[ℝ] Packet 1 where
  toFun u _ := u l
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def put (l : Fin r) : Packet 1 →ₗ[ℝ] Packet r where
  toFun W i := if i = l then W 0 else 0
  map_add' u w := by
    ext1 i
    by_cases hi : i = l <;> simp [hi]
  map_smul' a u := by
    ext1 i
    by_cases hi : i = l <;> simp [hi]

lemma take_put (i : Fin r) (V : Packet 1) :
    take i (put l V) = if i = l then V else 0 := by
  ext1 j
  have : j = 0 := Subsingleton.elim _ _
  by_cases hi : i = l <;> simp [take,put,hi,this]

lemma take_real (hu : RealPacket M u) (l : Fin r) :
    RealPacket (single (M l)) (take l u) := fun _ => hu l

lemma put_real (hv : RealPacket (single (M l)) V) : RealPacket M (put l V) := by
  intro i
  by_cases hi : i = l
  · subst i
    simpa only [put,LinearMap.coe_mk,AddHom.coe_mk,ite_true,single] using hv 0
  simpa [put,hi] using Packets.zero M i

lemma off (v : Normal) (Y : Cylinder) (h : ℝ) (m : ℕ) (f : Wave) :
    cylinderForm v Y h m 0 f = 0 := by
  simp [cylinderForm,jetForm,waveJet,jetNormal,jetTangent,sesq,cylInt,dx,dz]

lemma put_pair (l : Fin r) (V : Packet 1) (u : Packet r) :
    packetPair (put l V) u = packetPair V (take l u) := by
  unfold packetPair
  rw [Finset.sum_eq_single l]
  · simp [put,take]
  · intro i _ hi
    simp [put,hi,bracket,cylInt]
  simp

lemma pair_put (l : Fin r) (V : Packet 1) (u : Packet r) :
    packetPair u (put l V) = packetPair (take l u) V := by
  unfold packetPair
  rw [Finset.sum_eq_single l]
  · simp [put,take]
  · intro i _ hi
    simp [put,hi,bracket,cylInt]
  simp

lemma put_form (v : Normal) (M : Fin r → Cylinder) (h : ℝ) (l : Fin r) (V : Packet 1)
    (u : Packet r) :
    packetForm v M h (put l V) u = packetForm v (single (M l)) h V (take l u) := by
  unfold packetForm
  rw [Finset.sum_eq_single l]
  · simp [put,take,single]
  · intro i _ hi
    simp [put,hi,off]
  simp

lemma system (P : Packets.System v M h) (l : Fin r) :
    Nonempty (Packets.System v (single (M l)) h) := ⟨P.S,P.matchProfile,fun _ => P.valid l⟩

end Corner.PacketParts
