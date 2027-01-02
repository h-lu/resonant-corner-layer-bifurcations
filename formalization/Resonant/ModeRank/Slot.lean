module
public import Resonant.ModeRank.Frame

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

lemma member (P : Packets.System v (single M) h)
    (hu : u ∈ band v (single M) h A) : u 0 m ∈ space v M h m A := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨a,hb,ht⟩ := hu
    by_cases hn : u 0 (m:ℤ) = 0
    · rw [hn]; exact Submodule.zero_mem _
    obtain ⟨f,hf,z,hz⟩ := PacketSpace.component P ht hn
    rw [hz]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a,hb,hf⟩)
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ hi hj => exact Submodule.add_mem _ hi hj
  | smul c _ _ hi => exact Submodule.smul_of_tower_mem _ c hi

lemma paired (P : Packets.System v (single M) h) (hm : admissible M m)
    (hf : f ∈ space v M h m A) : pair (0:Fin 1) m f ∈ band v (single M) h A := by
  suffices ∀ α : ℂ, pair (0:Fin 1) m (α • f) ∈ band v (single M) h A by
    simpa using this 1
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a,hb,ht⟩ := hf
    exact HarmonicBlock.lift P hm hb ht
  | zero => simp
  | add _ _ _ _ hi hj =>
    intro α
    rw [smul_add, map_add]
    exact Submodule.add_mem _ (hi α) (hj α)
  | smul c _ _ hi => intro α; rw [smul_smul]; exact hi _

def slot (P : Packets.System v (single M) h) (A : Set ℝ) (m : ℕ) :
    band v (single M) h A →ₗ[ℝ] space v M h m A where
  toFun u := ⟨u.val 0 m,member P u.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma injective (P : Packets.System v (single M) h)
    (H : Slice v M h m) (ha : ∀ a ∈ A, |a| ≤ h^8) :
    Function.Injective (slot P A m) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  apply Subtype.ext
  funext i d
  have : i = 0 := Subsingleton.elim _ _
  subst i
  exact BandRank.slot_zero P (q := fun _ => m) (fun _ => H) ha u.property
    (l := 0) (congrArg Subtype.val hu) d

lemma positive (P : Packets.System v (single M) h)
    (H : Slice v M h m) (ha : ∀ a ∈ A, |a| ≤ h^8) (hm : 0 < m) :
    finrank ℝ (band v (single M) h A) = finrank ℝ (space v M h m A) := by
  apply LinearEquiv.finrank_eq (LinearEquiv.ofBijective (slot P A m) ⟨injective P H ha,?_⟩)
  intro f
  exact ⟨⟨_,paired P H.allowed f.property⟩, Subtype.ext (pos hm _ _)⟩

end Corner.ModeRank
