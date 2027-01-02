module
public import Resonant.ModeRank.Zero

@[expose] public noncomputable section
namespace Corner.ModeRank
open Set Filter Topology MeasureTheory Meridian
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 460000
open CenterRank (single)

open PacketSpace (band)
open BandRank (Slice)
open HarmonicBlock
open Module
open Centers (admissible)
variable {r k n m i j p : ℕ} {v : Normal} {M : Cylinder} {h a b c t ε δ ρ C : ℝ}
  {A : Set ℝ} {L : Levels} {ψ : Traveling} {σ : Bool}
  {e : Fin k → Packet 1} {u w z : Packet 1} {l : ℤ} {f g : Wave} {α β : ℂ}
  {P : Packets.System v (single M) h}

def weight (m : ℕ) := if m = 0 then 1 else 2

lemma rank (P : Packets.System v (single M) h) (H : Slice v M h m)
    (ha : ∀ a ∈ A, |a| ≤ h^8) (hb : BddAbove A) (hc : CCount v M h m A p) :
    finrank ℝ (band v (single M) h A) = weight m * p := by
  have he := (dimension ((P.bound 0).data P.matchProfile m) (P.regular 0 (m:ℤ)) hb hc).2
  by_cases hm : m = 0
  · subst m
    have he' := zero_rank P H ha
    rw [he] at he'
    simp only [weight, ite_true, one_mul]
    omega
  rw [positive P H ha (Nat.pos_of_ne_zero hm), he, weight, ite_eq_right hm]

open PacketParts (take put)
variable {N : Fin r → Cylinder} {q : Fin r → ℕ}

def parts (D : Packets.System v N h) (A : Set ℝ) :
    band v N h A →ₗ[ℝ] (∀ l, band v (single (N l)) h A) where
  toFun u l := ⟨_,PacketParts.take_mem D u.property l⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma bijective (D : Packets.System v N h) :
    Function.Bijective (parts D A) := by
  constructor
  · intro u w hu
    apply Subtype.ext
    funext l
    exact congrArg (fun f => f 0) (congrArg Subtype.val (congrFun hu l))
  intro f
  refine ⟨⟨∑ l, put l (f l).val, Submodule.sum_mem _ (fun l _ =>
    PacketParts.put_mem D (f l).property)⟩,?_⟩
  funext i
  apply Subtype.ext
  change take i (∑ l, put l (f l).val) = (f i).val
  simp [map_sum,PacketParts.take_put]

lemma total (D : Packets.System v N h) (H : ∀ l, Slice v (N l) h (q l))
    (ha : ∀ a ∈ A, |a| ≤ h^8) :
    finrank ℝ (band v N h A) = ∑ l, finrank ℝ (band v (single (N l)) h A) := by
  have hfd (l : Fin r) : FiniteDimensional ℝ (band v (single (N l)) h A) :=
    (BandRank.size ((PacketParts.system D l).some) (q := fun _ => q l) (fun _ => H l) ha).1
  rw [LinearEquiv.finrank_eq (LinearEquiv.ofBijective (parts D A) (bijective D)),
    Module.finrank_pi_fintype]

end Corner.ModeRank
