module
public import Resonant.Roam.Pull

@[expose] public noncomputable section
namespace Corner.Roam
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped ContDiff RealInnerProductSpace NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Outside Zoom
variable {N n j k : ℕ} {d : Data N} {S : Set (Data N)} {D : Set (E N)}
  {x y e : E N} {f g u p : Field N} {s r₀ t ε : ℝ}
  {ι : Type} {l : Filter ι} {U : Ultrafilter ι} {A F : ι → Field N} {P : ι → Data N}
  {Φ Ψ : ι → E N → E N} {L : ι → Set (E N)}
  {b a : ι → E N} {r h c : ι → ℝ} {B θ κ C ρ : ℝ} {M : ℕ} {v : Normal}
  {R : Refs N} {Y : Directions N}

lemma state_tangent (V : View U P d a h y)
    (ho : Orders M θ) (hm : ∀ᶠ i in U, Member (P i) B M θ (h i) (A i)) :
    FlatAlong (d.normal y) (limF U (field a h P A)) := by
  intro j x
  obtain ⟨b,r,s,S⟩ := V.slice x
  have hu := S.scaled (state_jets V hm) (U := U) rfl 1 (standard j)
  have hq := S.scaled V.gap_jets (U := U) rfl 1 (standard j)
  simp only [dir] at hu hq
  have h0 := V.gap_tangent x (standard j)
  unfold gap at h0
  rw [h0] at hq
  have hp := (small_power V.zero (sub_pos.mpr ho.2.2)).const_mul B
  have hh := hp.add hq.abs
  rw [mul_zero,abs_zero,zero_add] at hh
  apply abs_nonpos_iff.mp
  refine le_of_tendsto_of_tendsto hu.abs hh ?_
  have ht := ho.1
  filter_upwards [V.pos,S.short,S.view.center,hm,V.flow.stream.geometry] with i hi hr hy hs hd
  simp only [pow_one,mul_inv_cancel₀ hi.ne',one_mul]
  refine (trace_cov hd hy hr (interior_smooth hd hs.1) 1 (fun _ => standard j)).trans
    (add_le_add ?_ le_rfl)
  apply (cov_le (P i) _ _ _ (fun _ => j)).trans
  simpa only [Nat.cast_one,mul_one] using hs.2.2.2.1 (b i) hy (h i*r i) hr 1 (by omega)

lemma entire (V : View U P d a h y)
    (ho : Orders M θ) (hm : ∀ᶠ i in U, Member (P i) B M θ (h i) (A i)) :
    Entire (d.κ y) B (trace (d.normal y) (limF U (field a h P A))) := by
  have ht := state_tangent V ho hm
  have hs := state_jets V hm
  refine ⟨trace_smooth hs.smooth _,fun s => ?_,fun s => ?_⟩
  · rw [← ht.lap (normal_norm V.flow.geom V.base) hs.smooth,state_limit V hm,V.gap_line]
    unfold trace
    ring
  · rw [← V.gap_line]
    let x := s • d.normal y
    exact le_of_tendsto ((hs.bdd.lim x).sub (V.gap_jets.bdd.lim x).abs).abs
      ((matching V hm ‖x‖).mono fun i hi => hi x le_rfl)

lemma central (V : View U P d a h y)
    (ho : Orders M θ) (hm : ∀ᶠ i in U, Member (P i) B M θ (h i) (A i)) :
    limF U (field a h P A) 0 ≠ 0 := by
  obtain ⟨v,hv⟩ := normalProfiles
  have hb := hm.exists.choose_spec.2.1
  have he := (entire V ho hm).classify hv.1 (V.flow.geom.positive _ V.base) hb
  rcases he with he|he
  · simpa [trace] using he.1.ne
  · simpa [trace] using he.1.ne'

end Corner.Roam
