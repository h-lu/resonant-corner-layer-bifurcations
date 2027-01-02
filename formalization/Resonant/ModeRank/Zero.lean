module
public import Resonant.ModeRank.Slot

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

def complexify (P : Packets.System v (single M) h) (A : Set ℝ) :
    (band v (single M) h A × band v (single M) h A) →ₗ[ℝ] space v M h 0 A where
  toFun u := slot P A 0 u.1 + Complex.I • slot P A 0 u.2
  map_add' x y := by simp [smul_add, add_add_add_comm]
  map_smul' c u := by simp [smul_add,smul_comm Complex.I c]

lemma fixed (hu : u ∈ band v (single M) h A) (x y : ℝ) : (u 0 0 x y).im = 0 := by
  have he := Packets.mirror (BandRank.real hu) 0 0
  rw [neg_zero] at he
  have := congrArg (fun f : Wave => (f x y).im) he
  simp [Pi.star_apply] at this
  linarith

lemma inject (P : Packets.System v (single M) h)
    (H : Slice v M h 0) (ha : ∀ a ∈ A, |a| ≤ h^8) :
    Function.Injective (complexify P A) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨u,w⟩ he
  have eq : u.val 0 0 + Complex.I • w.val 0 0 = 0 := congrArg Subtype.val he
  have hh (x y : ℝ) : (u.val 0 0 x y).re = 0 ∧ (w.val 0 0 x y).re = 0 := by
    have he := congrFun (congrFun eq x) y
    simpa [Complex.ext_iff, fixed w.property, fixed u.property] using he
  refine Prod.ext ?_ ?_ <;> apply injective P H ha <;>
    apply Subtype.ext <;> funext x y
  · exact Complex.ext (hh x y).1 (fixed u.property x y)
  · exact Complex.ext (hh x y).2 (fixed w.property x y)

lemma surject (P : Packets.System v (single M) h) (hm : admissible M 0) :
    Function.Surjective (complexify P A) := by
  intro f
  let u (c : ℂ) : band v (single M) h A :=
    ⟨_,paired P hm (Submodule.smul_mem _ c f.property)⟩
  refine ⟨(u (1/2),u (-Complex.I/2)), Subtype.ext ?_⟩
  change pair (0:Fin 1) 0 ((1/2:ℂ) • f.val) 0 0 +
    Complex.I • pair (0:Fin 1) 0 ((-Complex.I/2) • f.val) 0 0 = f.val
  rw [HarmonicBlock.base,HarmonicBlock.base]
  funext x y
  apply Complex.ext <;> simp [Pi.star_apply] <;> ring

lemma zero_rank (P : Packets.System v (single M) h)
    (H : Slice v M h 0) (ha : ∀ a ∈ A, |a| ≤ h^8) :
    2 * finrank ℝ (band v (single M) h A) = finrank ℝ (space v M h 0 A) := by
  have := LinearEquiv.finrank_eq (LinearEquiv.ofBijective (complexify P A)
    ⟨inject P H ha, surject P H.allowed⟩)
  have hfd := (BandRank.size P (q := fun _ => 0) (fun _ => H) ha).1
  rwa [Module.finrank_prod, ← two_mul] at this

end Corner.ModeRank
