module
public import Resonant.Concentration.Select
public import Resonant.Concentration.Smooth
public import Resonant.Zoom.Kernel
public import Resonant.Zoom.Reference

@[expose] public noncomputable section
namespace Corner.Concentration
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
variable {n : ℕ} {z u w : E N} {a b M R K L t ε : ℝ} {S : Set (E N)}
    {f g φ : Field N} {U : Family N}
open Physical Counting
variable {c A B : ℝ}
open Outside Virial RefBuild
variable {T : Collar d} {v : Normal} {D : Set (E N)}
open Zoom Flatten
variable {ι : Type} {𝓕 : Ultrafilter ι} {b₀ X : ι → E N}
    {H eig : ι → ℝ} {ψ : ι → Field N} {w₀ : E N}

def magnify (b₀ X : ι → E N) (H : ι → ℝ) (ψ : ι → Field N) :=
  Zoom.sample b₀ H (fun i => (ψ i (X i))⁻¹) ψ

structure Blowup (𝓕 : Ultrafilter ι) (d : Data N) (v : Normal) (D : Set (E N))
    (U : Family N) (T : Collar d) (b₀ X : ι → E N) (H eig : ι → ℝ) (ψ : ι → Field N)
    (y w₀ : E N) (M R L : ℝ) : Prop where
  geom : Geometry d
  ref : Reference v d D U
  view : View 𝓕 d b₀ H y
  limit : Tendsto eig 𝓕 (𝓝 0)
  mode : ∀ᶠ i in 𝓕, Mode d (H i) (U (H i)) (eig i) (ψ i)
  pos : 0 < M
  chosen : ∀ᶠ i in 𝓕, Picked d T M R L (H i) (ψ i) (X i)
  center : Tendsto (fun i => offset (H i) (b₀ i) (X i)) 𝓕 (𝓝 w₀)
  vanish : Tendsto (fun i => noise (side T (H i) (ψ i)) (H i)) 𝓕 (𝓝 0)

namespace Blowup
variable (P : Blowup 𝓕 d v D U T b₀ X H eig ψ y w₀ M R L)
include P

lemma sizes : ∀ R' : ℝ, ∀ᶠ i in 𝓕, ∀ z, ‖z‖ ≤ R' →
    |magnify b₀ X H ψ i z| ≤ M * price (z - offset (H i) (b₀ i) (X i)) := by
  intro R'
  filter_upwards [P.chosen,P.view.inside P.geom R',P.view.pos] with i hi hu hp z hz
  let u := offset (H i) (b₀ i) (X i)
  have he : X i + H i • (z-u) = b₀ i + H i • z := by
    unfold u offset
    rw [smul_sub,smul_inv_smul₀ hp.ne']; abel
  have ht := hi.growth (z-u) (he.symm ▸ subset_closure (hu _ hz))
  rw [he] at ht
  simp only [magnify,Zoom.sample,zoom,abs_mul,abs_inv,inv_mul_le_iff₀ (abs_pos.mpr hi.value)]
  rwa [mul_comm |ψ i (X i)|]

lemma bounded : Bdd 𝓕 (magnify b₀ X H ψ) := by
  intro R'
  have ht := P.center.norm.eventually (Iio_mem_nhds (show ‖w₀‖ < ‖w₀‖+1 by linarith))
  refine ⟨M * cost N (R' + (‖w₀‖+1)),mul_pos P.pos (cost_pos ..),?_⟩
  filter_upwards [P.sizes R',ht] with i hs hh z hz
  exact (hs _ hz).trans (mul_le_mul_of_nonneg_left
    (price_le ((norm_sub_le ..).trans (add_le_add hz (le_of_lt hh)))) P.pos.le)

lemma local_reg : Local 𝓕 (magnify b₀ X H ψ) := by
  obtain ⟨c,_,C,_,he⟩ := lower P.geom P.ref.1 P.ref.2.2.1
  refine (P.view.window P.geom).local_reg _ ?_
  filter_upwards [P.mode,P.view.small.eventually he,P.view.small.eventually
    (smoothN P.ref.1)] with i hi hp hs
  exact smooth_mode hp hs.2 hi

lemma equation : ∀ R' : ℝ, ∀ᶠ i in 𝓕, ∀ z, ‖z‖ ≤ R' →
    Lap (magnify b₀ X H ψ i) z = (state d b₀ H (U ∘ H) i z + state d b₀ H (U ∘ H) i z -
      eig i) * magnify b₀ X H ψ i z := by
  obtain ⟨c,_,C,_,he⟩ := lower P.geom P.ref.1 P.ref.2.2.1
  intro R'
  filter_upwards [P.mode,P.view.small.eventually he,P.view.inside P.geom R'] with i hm hp hu z hz
  have hk := subset_closure (hu z hz)
  simp only [magnify,Zoom.sample,state,Function.comp_apply]
  unfold Zoom.sample
  rw [Zoom.sample_lap (hm.1.1 _ hk),lap_eq hp hm hk]
  simp only [zoom,Z,Pi.sub_apply,div_eq_mul_inv]
  ring

lemma jets : BoundedJets 𝓕 (magnify b₀ X H ψ) := by
  have hk := P.view.ref_jets P.geom P.ref
  have hc : BoundedJets 𝓕 (fun i (_ : E N) => eig i) := .const (limited P.limit)
  have ht := (hk.add hk).sub hc
  refine boot P.local_reg P.bounded (fun n ih => ((ht.2 n).mul ih ht.1 P.local_reg).congr ?_)
  intro R'
  exact (P.equation R').mono fun _ h z hz => (h z hz).symm

end Blowup

end Corner.Concentration
