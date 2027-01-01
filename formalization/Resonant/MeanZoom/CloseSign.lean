module
public import Resonant.MeanZoom.Outer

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

lemma Sheet.close_sign (J : Sheet v d S D R) (hv : Calibrated v) (hρ : 0 < ρ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ p ∈ S, ∀ u, SupLE d (u-baseR d D R p t) (t^(1+ρ)) → ProfileSign (d.mean p) D u := by
  have hd := J.base
  have hD := J.label
  suffices hh : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ p ∈ S, ∀ u, SupLE d (u-baseR d D R p t) (t^(1+ρ)) →
      ∀ x ∈ d.surface, RightSign (d.mean p) D u x by
    filter_upwards [hh] with t ht p hp u hu
    exact ⟨fun x hx => (ht p hp u hu x (hD.1 hx)).1 hx,fun x hx => (ht p hp u hu x hx.1).2 hx.2⟩
  by_contra! he
  obtain ⟨h,ht,ha⟩ := exists_seq_forall_of_frequently he
  choose P hp A hm a hy hn using ha
  let U := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨y,hy',hb⟩ := cluster (U := U) (a := a) hd.2.2.2.2.2.1 (Eventually.of_forall hy)
  have V : View U d a h y :=
    ⟨Eventually.of_forall hy,hb,hy',ht.mono_left (Ultrafilter.of_le _)⟩
  have hu : Tendsto (fun i => (A i (a i)-baseR d D R (P i) (h i) (a i))/h i) U (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ (small_power V.zero hρ)
    filter_upwards [V.pos] with i hi
    rw [Function.comp_apply,abs_div,abs_of_pos hi,div_le_iff₀ hi,mul_comm,← Real.rpow_one (h i)]
    simpa only [Real.rpow_one,Real.rpow_add hi,Pi.sub_apply] using hm i _ (hy i).1
  have hr := J.reference_at V (P := P) (Eventually.of_forall hp) (tendsto_const_nhds (x := (0:ℝ)))
  have hs : Tendsto (fun i => (A i (a i)-P i (a i))/h i) U (𝓝 (W₀ v d D y 0)) := by
    have h := hu.add hr
    rw [zero_add] at h
    exact h.congr' (Eventually.of_forall fun i => by simp [Data.atR,seqR,← add_div])
  obtain ⟨h1,h2⟩ := W_sign hd hv hD hy'
  by_cases hyD : y ∈ D
  · obtain ⟨i,hi,hj,hh⟩ := ((V.stay hd hD).and
      (V.pos.and (hs.eventually (Iio_mem_nhds (h1 hyD))))).exists
    exact hn i ⟨fun _ => sub_neg.mp (((div_lt_iff₀ hj).mp hh).trans_eq (zero_mul _)),
      fun h => (h (hi.mpr hyD)).elim⟩
  · obtain ⟨i,hi,hj,hh⟩ := ((V.stay hd hD).and
      (V.pos.and (hs.eventually (Ioi_mem_nhds (h2 hyD))))).exists
    exact hn i ⟨fun h => (hyD (hi.mp h)).elim,
      fun _ => sub_pos.mp ((div_pos_iff_of_pos_right hj).mp hh)⟩



end Corner.MeanZoom
