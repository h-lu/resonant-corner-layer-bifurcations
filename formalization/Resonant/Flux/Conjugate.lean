module
public import Resonant.Flux.Bound

@[expose] public noncomputable section
namespace Corner.Flux
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {M : Cylinder} {v : Normal} {L : Levels}
  {u w f g : Wave} {y y' : H} {r s : graph S.A} {a h t b c C : ℝ}
  {i j : Axis} {p : Plane} {z x : ℝ} {G : Axis → Wave} {α β : ℂ}


lemma dz_star (hf : rapidWave f) : dz (star f) = star (dz f) := by
  funext z x
  exact (has_dz hf z x).star.deriv

lemma dx_star (hf : rapidWave f) : dx (star f) = star (dx f) := by
  funext z x
  exact (has_dx hf z x).star.deriv

lemma slot_star (hf : rapidWave f) (i : Axis) :
    atSlot (waveJet (star f)) i = star (atSlot (waveJet f) i) := by
  fin_cases i
  · rfl
  · exact dz_star hf
  exact dx_star hf

lemma row_star (hf : rapidWave f) (S : Scale) (M : Cylinder) (h : ℝ) (i : Axis) :
    rowWave S M h (star f) i = star (rowWave S M h f i) := by
  funext z x
  simp only [rowWave,part,slot_star hf,Pi.star_apply,Complex.star_def,
    Complex.conj_ofReal,map_sum,map_mul]

lemma total_star (hu : rapidWave u) (hg : ∀ i, rapidWave (G i))
    (v : Normal) (M : Cylinder) (h t a : ℝ) :
    total v M h t a (star u) (fun i => star (G i)) = star (total v M h t a u G) := by
  funext z x
  simp only [total,flatWave,divWave,Pi.smul_apply,Pi.add_apply,smul_eq_mul,
    dz_star hu,dx_star hu,dz_star (dz_rapid hu),dx_star (dx_rapid hu),
    dz_star (hg _),dx_star (hg _),Pi.star_apply,Complex.star_def,map_add,map_sub,
    map_mul,Complex.conj_ofReal]

lemma Major.star (hf : Major f c) : Major (star f) c := by
  intro z x
  simpa using hf z x

theorem Trial.conjugate (H : Trial v M S h t a c u G) :
    Trial v M S h t a c (star u) (fun i => star (G i)) := by
  refine ⟨star_rapid H.wave,fun _ => star_rapid (H.rows _),?_,fun i => ?_⟩
  · rw [total_star H.wave H.rows]
    exact H.bulk.star
  rw [row_star H.wave]
  have he : star (rowWave S M h u i - (h:ℂ) • G i) =
      star (rowWave S M h u i) - (h:ℂ) • star (G i) := by
    funext z x
    simp
  rw [← he]
  exact (H.row i).star


end Corner.Flux
