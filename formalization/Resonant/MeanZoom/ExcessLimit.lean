module
public import Resonant.MeanZoom.Diff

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

namespace Excess

variable (H : Excess U d S D R B M θ h c P A b)
    (V : View U d a h y) (J : Sheet v d S D R)

include H V J

lemma jets : BoundedJets U (sample a h c (diffR d D R P A h)) := by
  let W := V.window J.base
  have hS := H.small.eventually J.smooth
  have ha : Local U (sample a h c (diffR d D R P A h)) := W.local_reg _ (by
    filter_upwards [H.member,hS,H.picks] with i hi hr hp x hx
    exact (interior_smooth (J.geom hp) hi.1 x hx).sub ((hr _ hp).2 x (subset_closure hx)))
  have hj := (state_jets (J.stream H.picks) V H.member).add (J.ref_jets V H.picks)
  have hr := (H.small_force J).sample_jets W
  apply boot ha (H.bounded W)
  intro n ih
  refine (((hj.2 n).mul ih hj.1 ha).add (hr.2 n) (hj.1.mul ha) hr.1).congr ?_
  intro L
  filter_upwards [W.inside L,H.member,hS,H.picks] with i hi hu hv hp x hx
  unfold delta
  rw [diff_lap (P := P) (D := D) (R := R) (t := fun _ => 1) (J.geom hp) (one_mul _).symm hu.1 (hv _ hp).1 (hi x hx)]
  simp only [ratioField,field,one_div,one_mul,one_pow,mul_one]
  rfl

lemma limit_bounded (x : E N) : |limF U (sample a h c (diffR d D R P A h)) x| ≤ 1 := by
  apply le_of_tendsto (((H.jets V J).bdd.lim x).abs)
  filter_upwards [H.peak,V.inside J.base ‖x‖] with i hi hx
  exact hi.2.2 _ (subset_closure (hx _ le_rfl))

lemma tangent (hv : Calibrated v) :
    FlatAlong (d.normal y) (limF U (sample a h c (diffR d D R P A h))) := by
  have hd := J.base
  intro j
  have hJ := H.jets V J
  apply D_zero (n := M) hJ.smooth (H.limit_bounded V J)
  intro x
  obtain ⟨b',r,s,S⟩ := V.slice hd x
  have hu := S.scaled hd hJ (U := U) rfl M (standard j)
  obtain ⟨C,hC,hb⟩ := J.ref_trace_bound hv M
  have hh := H.rate.const_mul (B+C)
  rw [mul_zero] at hh
  apply abs_nonpos_iff.mp
  refine le_of_tendsto_of_tendsto hu.abs hh ?_
  filter_upwards [V.pos,S.short hd,S.view.center,H.member,H.pos,H.small.eventually hb,
    H.small.eventually J.smooth,H.picks,V.zero.eventually (Iio_mem_nhds zero_lt_one)]
    with i hi hr hy hs hc he hs' hp ht
  rw [abs_mul,abs_of_pos (mul_pos (pow_pos hi M) hc)]
  have hbr := restrict_bound (J.geom hp) (fun z hz => (hs' _ hp).2 z (subset_closure hz)) hs
    hy hr (le_of_lt ht) (he _ hp _ hy _ hr) hC
  rw [Means.norm_eq] at hbr
  have hle := (cov_le d (restrict d (diffR d D R P A h i) (h i*r i)) M (b' i)
    (fun _ => j)).trans hbr
  refine (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ h i^M*c i)).trans_eq ?_
  have hpow : h i ^ (1+m₀ M θ) = h i^M * h i^(1-θ*M) := by
    rw [show 1+m₀ M θ = M+(1-θ*M) by unfold m₀; ring,Real.rpow_add hi,Real.rpow_natCast]
  rw [hpow]; ring

lemma limit_lap (x : E N) :
    Lap (limF U (sample a h c (diffR d D R P A h))) x =
    (limF U (field a h P A) x + limF U (field a h P (seqR d D R P h)) x) *
      limF U (sample a h c (diffR d D R P A h)) x := by
  have hJ := H.jets V J
  have hu := ((state_jets (J.stream H.picks) V H.member).bdd.lim x).add ((J.ref_jets V H.picks).bdd.lim x)
  have hr := (H.small_force J).value
    (b := fun i => a i+h i • x) ((V.inside J.base ‖x‖).mono fun _ hi => subset_closure (hi _ le_rfl))
  have ht := (hu.mul (hJ.bdd.lim x)).add hr
  rw [add_zero] at ht
  refine tendsto_nhds_unique (hJ.laplacian x) (ht.congr' ?_)
  filter_upwards [V.inside J.base ‖x‖,H.member,H.small.eventually J.smooth,H.picks] with i hi hu hv hp
  rw [diff_lap (P := P) (D := D) (R := R) (t := fun _ => 1) (J.geom hp) (one_mul _).symm hu.1 (hv _ hp).1 (hi x le_rfl)]
  simp only [ratioField,field,one_div,one_mul,one_pow,mul_one]

end Excess


lemma no_excess (H : Excess U d S D R B M θ h c P A b)
    (J : Sheet v d S D R) (hv : Calibrated v)
    (ho : Orders M θ) : False := by
  have hd := J.base
  have hD := J.label
  obtain ⟨a,y,r,s,V,ht,he⟩ := central_scale hd H.small (H.peak.mono fun _ h => h.1)
    (H.bounded_gap J)
  let f := limF U (sample a h c (diffR d D R P A h))
  have hj := H.jets V J
  have hs : ContDiff ℝ 2 (trace (d.normal y) f) := (trace_smooth hj.smooth _).of_le (by simp)
  have hb : ∀ t, |trace (d.normal y) f t| ≤ 1 := fun t => H.limit_bounded V J _
  have hz : trace (d.normal y) f = 0 := by
    apply normal_null hd hv hD V.base hs hb
    intro t
    rw [← (H.tangent V J hv).lap (normal_norm hd V.base) hj.smooth t]
    have hu := H.limit_lap V J (t • d.normal y)
    have hw := profile (J.stream H.picks) V hv ho hD H.member H.sign t
    have hr := J.reference_trace V H.picks (J.ref_jets V H.picks) t
    unfold trace at hw hr ⊢
    rw [hu,hw,hr,← two_mul]
  have ht' := (hj.tend tendsto_id (ht.smul (V.normal hd))).abs
  have hh : |trace (d.normal y) f s| = 1 := by
    apply tendsto_nhds_unique ht'
    apply tendsto_const_nhds.congr'
    filter_upwards [H.peak,he] with i hi ha
    rw [← hi.2.1,ha]
    simp only [Data.atR,sample,zoom,id_eq,mul_smul]
  simp [hz] at hh



end Corner.MeanZoom
