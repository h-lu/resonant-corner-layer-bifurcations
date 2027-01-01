module
public import Resonant.PacketParts.Parts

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

def space (v : Normal) (M : Cylinder) (h : ℝ) (m : ℕ) (A : Set ℝ) :=
  Submodule.span ℂ {f : Wave | ∃ a ∈ A, CMode v M h m a f}

lemma independent {I : Type} [Fintype I] {F : I → Wave} {y : I → Meridian.H}
    (hf : ∀ i, Rep (Meridian.unit • y i) (F i))
    (hi : LinearIndependent ℂ y) : LinearIndependent ℂ F := by
  rw [Fintype.linearIndependent_iff] at *
  intro c hc i
  have hr : Rep (Meridian.unit • ∑ j, c j • y j) (∑ j, c j • F j) := by
    rw [Finset.smul_sum]
    apply Rep.sum
    intro j _
    rw [smul_comm]
    exact (hf j).smul _
  rw [hc] at hr
  exact hi c ((smul_eq_zero.mp (hr.eq Rep.zero)).resolve_left Meridian.unit_ne) i

lemma dimension (D : Realization v M h m) (hd : Meridian.Regular D.prob)
    (ha : BddAbove A) (hc : CCount v M h m A p) :
    FiniteDimensional ℝ (space v M h m A) ∧ finrank ℝ (space v M h m A) = 2*p := by
  obtain ⟨R⟩ := Meridian.resolve D.prob
  choose e he hu using D.entry R hd
  have hh := D.count R ha he (orth_fields R.basis hu)
  have hm := hc.unique hh
  let J := R.val ⁻¹' A
  let e' (i : J) := e i
  let _ : Fintype J := (R.finite ha).fintype
  have hs : space v M h m A = Submodule.span ℂ (range e') := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro f ⟨b,hb,hf⟩
      have hx := R.finite_span ha ((D.classical hf.1).mp hf).2 hb
      rw [J_lift] at hx
      exact BandRank.representatives (fun i : J => R.basis i) e' (fun i => hu i) hf.1 hx fun i => (he i).1
    apply Submodule.span_le.mpr
    rintro f ⟨i,rfl⟩
    exact Submodule.subset_span ⟨_,i.2,he i⟩
  have : FiniteDimensional ℂ (space v M h m A) := hs.symm ▸
    FiniteDimensional.span_of_finite ℂ (Set.finite_range e')
  have : FiniteDimensional ℝ (space v M h m A) := Module.Finite.trans ℂ _
  have hi : LinearIndependent ℂ e' := independent (y := fun i : J => R.basis i)
    (fun i => hu i) (R.basis.orthonormal.linearIndependent.comp _ Subtype.val_injective)
  refine ⟨this,?_⟩
  rw [← finrank_mul_finrank ℝ ℂ,Complex.finrank_real_complex,hs,finrank_span_eq_card hi,
    Set.fintypeCard_eq_ncard,hm]

end Corner.ModeRank
