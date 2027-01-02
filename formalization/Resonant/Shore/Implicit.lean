module
public import Resonant.Shore.Wall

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


section Implicit
variable {X Z ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  {L : X →L[ℝ] Z} {G : Z → Z} {H : X → Z} {z : X} {l : Filter ι}
  {b : ι → X} {F : ι → Z → Z} {T : ι → X → Z}

lemma implicit_formula (hg : ContDiffAt ℝ ∞ G (H z)) (hh : ContDiffAt ℝ ∞ H z)
    (he : G ∘ H =ᶠ[𝓝 z] L) (hi : (fderiv ℝ G (H z)).IsInvertible) :
    fderiv ℝ H =ᶠ[𝓝 z] fun y => (fderiv ℝ G (H y)).inverse.comp L := by
  have hd := (hg.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp)
  have hv := (hh.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp)
  have ht := (hg.continuousAt_fderiv (by simp)).comp hh.continuousAt
  filter_upwards [he.eventually_nhds,hv,hh.continuousAt.eventually hd,
    ht.eventually hi.eventually_nhds] with y he hv hd hi
  have h := fderiv_comp y (hd.differentiableAt (by simp)) (hv.differentiableAt (by simp))
  change G ∘ H =ᶠ[𝓝 y] L at he
  rw [he.fderiv_eq,L.fderiv] at h
  apply ContinuousLinearMap.ext
  intro u
  exact (hi.inverse_apply_eq.mpr (DFunLike.congr_fun h u)).symm

lemma implicit_tracks (ht : Tendsto (fun i => T i (b i)) l (𝓝 (H z)))
    (hs : ∀ᶠ i in l, ContDiffAt ℝ ∞ (T i) (b i)) (hh : ContDiffAt ℝ ∞ H z)
    (he : ∀ᶠ i in l, (F i) ∘ (T i) =ᶠ[𝓝 (b i)] L) (he' : G ∘ H =ᶠ[𝓝 z] L)
    (hi : (fderiv ℝ G (H z)).IsInvertible)
    (h : Tracks l (fun i => T i (b i)) (H z) k F G) : Tracks l b z k T H := by
  induction k with
  | zero =>
    refine ⟨hh,hs,?_⟩
    rintro (_|j) hj
    · exact (continuousMultilinearCurryFin0 ℝ X Z).symm.continuous.continuousAt.tendsto.comp ht
    omega
  | succ k ih =>
    have hp := ih (h.down (Nat.le_succ k))
    have hd := h.diff.comp hp
    have hv := hd.value.eventually hi.eventually_nhds
    have h₁ := (Tracks.fixed (hi.contDiffAt_map_inverse (n := ∞)) hd.value k
      (hv.mono fun _ h => h.contDiffAt_map_inverse)).comp hd
    have h₂ := h₁.map (v := fun A : Z →L[ℝ] Z => A.comp L)
      (contDiff_id.clm_comp contDiff_const)
    refine hp.succ (h₂.change ?_ (implicit_formula h.here hh he' hi))
    filter_upwards [he,h.there,hs,hv] with i he hg hh hi
    exact implicit_formula hg hh he hi

end Implicit

end Corner.Shore
