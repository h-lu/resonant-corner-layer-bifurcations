module
public import Resonant.BandRank.Slice

@[expose] public noncomputable section
namespace Corner.BandRank
open Set Filter Topology MeasureTheory Meridian
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open Module
variable {r k n j m i p : ℕ} {v : Normal} {M : Fin r → Cylinder} {Y : Cylinder}
  {L : Levels} {ψ : Traveling} {h a b c t ε K J T S δ : ℝ} {A : Set ℝ}
  {e : Fin k → Packet r} {u w y z : Packet r} {x : E k} {f g : Wave}
  {P : Packets.System v M h} {l : Fin r} {d : ℤ} {μ : ℂ}
open Centers (admissible)
open PacketSpace (band)
variable {q : Fin r → ℕ}

variable (P) (H : ∀ l, Slice v (M l) h (q l)) (ha : ∀ a ∈ A, |a| ≤ h^8)
include P H ha

lemma slot_zero (hu : u ∈ band v M h A) (he : u l (q l) = 0) (d : ℤ) : u l d = 0 := by
  by_cases hd : d.natAbs = q l
  · have hx : d = (q l : ℤ) ∨ d = -(q l : ℤ) := by omega
    rcases hx with rfl|rfl
    · exact he
    rw [Packets.mirror (real hu), he, star_zero]
  exact active P (H l) ha hu hd

lemma size : FiniteDimensional ℝ (band v M h A) ∧ finrank ℝ (band v M h A) ≤ 4*r := by
  let S (l : Fin r) := MeridianSpan v (M l) h (q l) (h^3)
  have hs (l : Fin r) : FiniteDimensional ℝ (S l) := ((H l).rank P).1
  have hh (l : Fin r) : finrank ℝ (S l) ≤ 4 := ((H l).rank P).2
  have hm (l : Fin r) (u : band v M h A) : u.val l (q l) ∈ S l :=
    member P (fun a he => (ha a he).trans (pow_le_pow_of_le_one (H l).small.1.le (H l).small.2
      (by decide : 3 ≤ 8))) u.property _ _
  let F : band v M h A →ₗ[ℝ] (∀ l, S l) :=
    { toFun := fun u l => ⟨u.val l (q l),hm l u⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro u hu
    apply Subtype.ext
    funext l d
    exact slot_zero P H ha u.property (congrArg Subtype.val (congrFun hu l)) d
  have hf := FiniteDimensional.of_injective F hi
  refine ⟨hf,(LinearMap.finrank_le_finrank_of_injective hi).trans ?_⟩
  rw [Module.finrank_pi_fintype]
  exact (Finset.sum_le_sum (s := Finset.univ) (fun l _ => hh l)).trans (by simp [mul_comm])

lemma count : ∃ k ≤ 4*r, MCount v M h A k := by
  obtain ⟨hf,hb⟩ := size P H ha
  exact ⟨_,hb,PacketSpace.count P⟩

end Corner.BandRank
