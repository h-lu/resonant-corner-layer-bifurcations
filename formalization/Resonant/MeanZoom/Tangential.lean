module
public import Resonant.MeanZoom.State

@[expose] public noncomputable section
namespace Corner.MeanZoom
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped ContDiff RealInnerProductSpace NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Outside Zoom
variable {N n j k : ℕ} {d : Data N} {S : Set (Field N)} {D : Set (E N)}
  {x y e : E N} {f g u p : Field N} {s r₀ t ε : ℝ}
  {ι : Type} {l : Filter ι} {U : Ultrafilter ι} {A P Q : ι → Field N}
  {b a : ι → E N} {r h c : ι → ℝ} {B θ κ C ρ : ℝ} {M : ℕ} {v : Normal}
  {R : Refs N} {W : Jets N} {Y : Directions N}

lemma state_tangent (hP : Stream U d P) (V : View U d a h y)
    (ho : Orders M θ) (hm : ∀ᶠ i in U, Member (d.mean (P i)) B M θ (h i) (A i)) :
    FlatAlong (d.normal y) (limF U (field a h P A)) := by
  intro j x
  obtain ⟨b,r,s,S⟩ := V.slice hP.base x
  have hu := S.scaled hP.base (state_jets hP V hm) (U := U) rfl 1 (standard j)
  have hq := S.scaled hP.base (V.gap_jets hP.base) (U := U) rfl 1 (standard j)
  simp only [dir] at hu hq
  have h0 := V.gap_tangent hP.base x (standard j)
  unfold gap at h0
  rw [h0] at hq
  have hp := (small_power V.zero (sub_pos.mpr ho.2.2)).const_mul B
  have hh := hp.add hq.abs
  rw [mul_zero,abs_zero,zero_add] at hh
  apply abs_nonpos_iff.mp
  refine le_of_tendsto_of_tendsto hu.abs hh ?_
  have ht := ho.1
  filter_upwards [V.pos,S.short hP.base,S.view.center,hm,hP.geometry] with i hi hr hy hs hd
  simp only [pow_one,mul_inv_cancel₀ hi.ne',one_mul]
  refine (trace_cov hd hy hr (interior_smooth hd hs.1) 1 (fun _ => standard j)).trans
    (add_le_add ?_ le_rfl)
  apply (cov_le (d.mean (P i)) _ _ _ (fun _ => j)).trans
  simpa only [Nat.cast_one,mul_one] using hs.2.2.2.1 (b i) hy (h i*r i) hr 1 (by omega)

lemma state_limit (hP : Stream U d P) (V : View U d a h y)
    (hm : ∀ᶠ i in U, Member (d.mean (P i)) B M θ (h i) (A i)) (x : E N) :
    Lap (limF U (field a h P A)) x =
      (limF U (field a h P A) x)^2 - (limF U (gap d a h) x)^2 := by
  have hu := state_jets hP V hm
  have hg := V.gap_jets hP.base
  have hp := (hP.small V.zero).value (b := fun i => a i + h i • x)
    ((V.inside hP.base ‖x‖).mono fun _ hi => subset_closure (hi _ le_rfl))
  have he := (((hu.bdd.lim x).mul (hu.bdd.lim x)).sub
    ((hg.bdd.lim x).mul (hg.bdd.lim x))).sub hp
  simp only [sub_zero,← sq] at he
  apply tendsto_nhds_unique (hu.laplacian x)
  apply he.congr'
  filter_upwards [hm,V.inside hP.base ‖x‖,hP.geometry] with i hi hx hd
  simp only [sq,Function.comp_def]
  exact (state_identity hd hi.1 (hx x le_rfl)).symm

lemma entire (hP : Stream U d P) (V : View U d a h y)
    (ho : Orders M θ) (hm : ∀ᶠ i in U, Member (d.mean (P i)) B M θ (h i) (A i)) :
    Entire (d.κ y) B (trace (d.normal y) (limF U (field a h P A))) := by
  have ht := state_tangent hP V ho hm
  have hs := state_jets hP V hm
  refine ⟨trace_smooth hs.smooth _,fun s => ?_,fun s => ?_⟩
  · rw [← ht.lap (normal_norm hP.base V.base) hs.smooth,state_limit hP V hm,V.gap_line hP.base]
    unfold trace
    ring
  · rw [← V.gap_line hP.base]
    let x := s • d.normal y
    exact le_of_tendsto ((hs.bdd.lim x).sub ((V.gap_jets hP.base).bdd.lim x).abs).abs
      ((matching hP V hm ‖x‖).mono fun i hi => hi x le_rfl)

lemma central (hP : Stream U d P) (V : View U d a h y)
    (ho : Orders M θ) (hm : ∀ᶠ i in U, Member (d.mean (P i)) B M θ (h i) (A i)) :
    limF U (field a h P A) 0 ≠ 0 := by
  obtain ⟨v,hv⟩ := normalProfiles
  have hb := hm.exists.choose_spec.2.1
  have he := (entire hP V ho hm).classify hv.1 (hP.base.positive _ V.base) hb
  rcases he with he|he
  · simpa [trace] using he.1.ne
  · simpa [trace] using he.1.ne'



end Corner.MeanZoom
