module
public import Resonant.OneSided.Peak
public import Resonant.Continuation.Result

@[expose] public noncomputable section
namespace Corner.OneSided
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 550000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Nonlinear
open scoped RealInnerProductSpace
variable {N : ℕ} {d : Data N} {x y z w : E N} {D : Set (E N)} {f g φ : Field N}
  {i j n M : ℕ} {a b c h r s t R C ε : ℝ} {v : Normal} {U : Family N}
  {ι : Type} {l : Filter ι} {𝓕 : Ultrafilter ι} {e H : ι → ℝ}
  {b₀ X : ι → E N} {ψ : ι → Field N}


open Zoom Concentration
namespace Focus
variable (P : Focus 𝓕 d v D U b₀ X H e ψ y w)
include P

lemma bound : Bdd 𝓕 (magnify b₀ X H ψ) := by
  intro R
  refine ⟨1,one_pos,?_⟩
  filter_upwards [P.peak,P.view.inside P.geom R] with i hi h z hz
  simp only [magnify,Zoom.sample,zoom,abs_mul,abs_inv,inv_mul_le_iff₀
    (abs_pos.mpr hi.nz),mul_one]
  exact hi.top _ (subset_closure (h z hz))

lemma smooth : Local 𝓕 (magnify b₀ X H ψ) := by
  obtain ⟨c,_,C,_,he⟩ := Counting.lower P.geom P.ref.1 P.ref.2.2.1
  refine (P.view.window P.geom).local_reg _ ?_
  filter_upwards [P.mode,P.view.small.eventually he,P.view.small.eventually
    (Zoom.smoothN P.ref.1)] with i hi hp hs
  exact smooth_mode hp hs.2 hi

lemma lap : ∀ R : ℝ, ∀ᶠ i in 𝓕, ∀ z, ‖z‖ ≤ R →
    Lap (magnify b₀ X H ψ i) z = (state d b₀ H (U ∘ H) i z +
      state d b₀ H (U ∘ H) i z - e i) * magnify b₀ X H ψ i z := by
  obtain ⟨c,_,C,_,he⟩ := Counting.lower P.geom P.ref.1 P.ref.2.2.1
  intro R
  filter_upwards [P.mode,P.view.small.eventually he,P.view.inside P.geom R] with i hm hp hu z hz
  have hk := subset_closure (hu z hz)
  simp only [magnify,Zoom.sample,state,Function.comp_apply]
  unfold Zoom.sample
  rw [Zoom.sample_lap (hm.1.1 _ hk),lap_eq hp hm hk]
  simp only [zoom,Z,Pi.sub_apply,div_eq_mul_inv]
  ring

lemma jets : BoundedJets 𝓕 (magnify b₀ X H ψ) := by
  have hk := P.view.ref_jets P.geom P.ref
  have hc : BoundedJets 𝓕 (fun i (_ : E N) => e i) := .const (limited P.limit)
  have ht := (hk.add hk).sub hc
  refine boot P.smooth P.bound (fun n ih => ((ht.2 n).mul ih ht.1 P.smooth).congr ?_)
  intro R
  exact (P.lap R).mono fun _ h z hz => (h z hz).symm

lemma one : limF 𝓕 (magnify b₀ X H ψ) w = 1 := by
  apply tendsto_nhds_unique (P.jets.tend tendsto_id P.center)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [P.peak,P.view.pos] with i hi hh
  simp only [magnify,Zoom.sample,zoom,id_eq,back hh,inv_mul_cancel₀ hi.nz]

lemma limit_lap (z : E N) :
    Lap (limF 𝓕 (magnify b₀ X H ψ)) z =
      2*limF 𝓕 (state d b₀ H (U ∘ H)) z * limF 𝓕 (magnify b₀ X H ψ) z := by
  apply tendsto_nhds_unique (P.jets.laplacian z)
  have hu := (P.view.ref_jets P.geom P.ref).bdd.lim z
  have he := (((hu.add hu).sub P.limit).mul (P.jets.bdd.lim z))
  rw [sub_zero,← two_mul] at he
  exact he.congr' ((P.lap ‖z‖).mono fun _ ht => (ht z le_rfl).symm)

lemma detect {S : Set (E N)} (ho : IsOpen S) (hn : S.Nonempty) :
    ∃ z ∈ S, limF 𝓕 (magnify b₀ X H ψ) z ≠ 0 := by
  by_contra! h
  have hs := UC.propagation univ isOpen_univ isPreconnected_univ
    (fun z => 2*limF 𝓕 (state d b₀ H (U ∘ H)) z) (limF 𝓕 (magnify b₀ X H ψ))
    (continuous_const.mul (P.view.ref_jets P.geom P.ref).cts).continuousOn
    (fun _ _ => P.jets.smooth.contDiffAt.of_le (by simp))
    (fun x _ => by rw [P.limit_lap,neg_add_cancel]) ⟨S,ho,hn,subset_univ _,fun _ hx => h _ hx⟩
  exact one_ne_zero (P.one.symm.trans (hs (mem_univ w)))

end Focus

end Corner.OneSided
