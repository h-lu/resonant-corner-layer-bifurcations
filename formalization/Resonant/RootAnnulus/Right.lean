module
public import Resonant.RootAnnulus.Window

@[expose] public noncomputable section
namespace Corner.RootAnnulus
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
open DilateField PhaseIndex
variable {W : E k → E k} {z : E k}
open NearZero
variable {R : ℝ}

lemma empty (ht : 0 ≤ t) (i : Fin 3) : ¬ Active false t 0 0 i := by
  simp [Active,ht.not_gt]

lemma complete (ht : 0 ≤ t) (h : Located W R d δ t r z) (Φ : E k → ℝ) :
    EndCriteria.Reduced Φ W false t r 0 0 := by
  have he : {p | Critical false t 0 0 0 p} = (∅ : Set Angles) :=
    eq_empty_iff_forall_notMem.mpr (fun _ hp => empty ht _ hp.1)
  have hh : EndCriteria.roots W r \ {z} = ∅ :=
    eq_empty_iff_forall_notMem.mpr (fun _ hx => ht.not_gt (h.rest _ hx).1)
  refine ⟨z,h.mem,h.center.2.2.2,0,fun i => ⟨contDiff_const,fun j θ => rfl⟩,
    fun _ => 0,?_,?_,fun _ hp => (empty ht _ hp.1).elim⟩
  · exact ⟨1,one_pos,0,fun _ hx => (empty ht _ hx.1).elim,
      fun i hi => (empty ht i hi).elim⟩
  · rw [he,hh]
    exact ⟨fun _ h => h.elim,fun _ h => h.elim,fun _ h => h.elim⟩

theorem right (ha : 0 < a) (hb : 0 < b) :
    ∃ ε > (0:ℝ), ∃ D > (0:ℝ), ∀ {Φ : E k → ℝ} {W F : E k → E k} {r t : ℝ},
      0 ≤ t → D < r → DilateField.Data Φ W F (base (radial b) (DilateField.sign a t)) r ε →
        EndCriteria.Reduced Φ W false t r 0 0 := by
  obtain ⟨d,hd,hh⟩ := (eventually_mem_nhdsWithin.and (locate (k := k) ha hb)).exists
  obtain ⟨ε,hε,h⟩ := (eventually_mem_nhdsWithin.and (hh 1 one_pos)).exists
  refine ⟨ε,hε,d,hd,fun ht hr H => ?_⟩
  obtain ⟨_,hz⟩ := h hr H
  exact complete ht hz _

end Corner.RootAnnulus
