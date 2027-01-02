module
public import Resonant.Shore.Tube
public import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod

@[expose] public noncomputable section
namespace Corner.Shore
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Flatten RefBuild Mobile Coast
variable {N : ℕ} {d e : Data N} {x y z a n : E N} {u w f g p q : Field N}
  {i j k : ℕ} {ρ r s t C K ε : ℝ} {S : Set (Data N)}
  {Φ Ψ : E N → E N} {B : ℕ → Data N} {P Q : ℕ → E N → E N} {X Y : ℕ → E N}
open Outside
variable {T : Collar d} {L : ∀ i, Collar (B i)} {u : ℕ → ℝ}


variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {F : E N × ℝ → Z} {G : ℕ → E N × ℝ → Z}

def mean (F : E N × ℝ → Z) (x : E N) := ∫ t : unitI, F (x,t)

def SmoothSlice (F : E N × ℝ → Z) (x : E N) :=
  ∃ U : Set (E N), IsOpen U ∧ x ∈ U ∧ ∃ V : Set (E N × ℝ), IsOpen V ∧
    U ×ˢ unitI ⊆ V ∧ ContDiffOn ℝ ∞ F V

lemma SmoothSlice.jets (h : SmoothSlice F x) (k : ℕ) :
    Continuous (fun t : unitI => iteratedFDeriv ℝ k (fun y => F (y,t)) x) := by
  obtain ⟨_,_,hx,_,ho,hm,hf⟩ := h
  exact (hf.continuousOn_iteratedFDeriv_partial ho (k := k) (by simp)).comp_continuous
    (continuous_const.prodMk continuous_subtype_val) (fun t => hm ⟨hx,t.2⟩)

lemma SmoothSlice.smooth (h : SmoothSlice F x) : ContDiffAt ℝ ∞ (mean F) x := by
  obtain ⟨U,hu,hx,_,ho,hm,hf⟩ := h
  have hh := TauCeti.contDiffOn_integral_smul_of_contDiffOn (n := ⊤) (U := U)
    unit_integrable continuous_subtype_val ho hf (fun _ hx t => hm ⟨hx,t.2⟩)
  unfold mean
  simpa only [one_smul] using hh.contDiffAt (hu.mem_nhds hx)

lemma SmoothSlice.diff (h : SmoothSlice F x) (k : ℕ) :
    iteratedFDeriv ℝ k (mean F) x =
      ∫ t : unitI, iteratedFDeriv ℝ k (fun y => F (y,t)) x := by
  obtain ⟨U,hu,hx,_,ho,hm,hf⟩ := h
  let : IsFiniteMeasure (volume : Measure unitI) :=
    (integrable_const_iff_isFiniteMeasure one_ne_zero).mp unit_integrable
  apply TauCeti.iteratedFDeriv_integral_of_continuous_jets (f := fun t : unitI => fun y => F (y,t)) hu _ _ k hx
  · intro t
    exact hf.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ hy => hm ⟨hy,t.2⟩)
  intro j
  exact (hf.continuousOn_iteratedFDeriv_partial ho (k := j) (by simp)).comp
    (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst)).continuousOn
    (fun z hz => hm ⟨hz.2,z.1.2⟩)


lemma mean_tracks (hg : ∀ i, SmoothSlice (G i) (X i)) (hf : SmoothSlice F x)
    (h : ∀ {σ : ℕ → ℕ}, Tendsto σ atTop atTop →
      ∀ {u : ℕ → ℝ} {s : ℝ}, (∀ i, u i ∈ unitI) → s ∈ unitI → Tendsto u atTop (𝓝 s) →
      Tracks atTop (X ∘ σ) x k (fun i y => G (σ i) (y,u i)) (fun y => F (y,s))) :
    Tracks atTop X x k (fun i => mean (G i)) (mean F) := by
  refine ⟨hf.smooth,.of_forall fun i => (hg i).smooth,fun j hj => ?_⟩
  obtain ⟨C,_,hc⟩ := Coast.bounded (A := unitI) isCompact_Icc
    (F := fun i t => ‖iteratedFDeriv ℝ j (fun y => G i (y,t)) (X i)‖)
    (fun {σ} hσ {u s} hu hs ht => ⟨_,((h hσ hu hs ht).atOrder j hj).norm⟩)
  simp_rw [fun i => (hg i).diff j,hf.diff j]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (.of_forall fun i => ((hg i).jets j).aestronglyMeasurable) ?_ ?_ ?_
  · exact hc.mono fun _ hi => .of_forall fun t => hi _ t.2
  · simp
  exact .of_forall fun t => (h (σ := id) tendsto_id (u := fun _ => t.val)
    (fun _ => t.2) t.2 tendsto_const_nhds).atOrder j hj

end Corner.Shore
