module
public import Resonant.Zoom.Normalized

@[expose] public noncomputable section
namespace Corner.Zoom
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical Up
open scoped Classical ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e a : E N} {r s : ℝ} {f g u : Field N} {F Φ : E N → E N}
variable {ι : Type} {l : Filter ι} {A P Q : ι → Field N}

open Outside
variable {U : Ultrafilter ι} {b a : ι → E N} {r h c : ι → ℝ}

variable {B θ : ℝ} {M : ℕ}

variable {v : Normal} {κ C ρ : ℝ} {W : Line} {D' : Set (E N)} {R : Family N}



namespace Excess

variable (H : Excess U d D' R B M θ h c A b)
    (V : View U d a h y) (hd : Geometry d) (hR : Reference v d D' R)

include H V hd hR

lemma jets : BoundedJets U (sample a h c (error R A h)) := by
  let W := V.window hd
  have hS := H.small.eventually (smoothN hR.1)
  have ha : Local U (sample a h c (error R A h)) := W.local_reg _ (by
    filter_upwards [H.member,hS] with i hi hr x hx
    exact (interior_smooth hd hi.1 x hx).sub (hr.2 x (subset_closure hx)))
  have hj := (V.state_jets hd H.member).add (V.ref_jets hd hR)
  have hr := (H.small_force hR).sample_jets W
  apply boot ha (H.bounded W)
  intro n ih
  refine (((hj.2 n).mul ih hj.1 ha).add (hr.2 n) (hj.1.mul ha) hr.1).congr ?_
  intro L
  filter_upwards [W.inside L,H.member,hS] with i hi hu hv x hx
  unfold delta
  rw [error_lap (t := fun _ => 1) hd (one_mul _).symm hu.1 hv.1 (hi x hx)]
  simp only [scaled,state,one_div,one_mul,one_pow,mul_one]
  rfl

lemma limit_bounded (x : E N) : |limF U (sample a h c (error R A h)) x| ≤ 1 := by
  apply le_of_tendsto (((H.jets V hd hR).bdd.lim x).abs)
  filter_upwards [H.peak,V.inside hd ‖x‖] with i hi hx
  exact hi.2.2 _ (subset_closure (hx _ le_rfl))

lemma tangent (hv : Calibrated v) (hD : Label d D') :
    FlatAlong (d.normal y) (limF U (sample a h c (error R A h))) := by
  intro j
  have hJ := H.jets V hd hR
  apply D_zero (n := M) hJ.smooth (H.limit_bounded V hd hR)
  intro x
  obtain ⟨b',r,s,S⟩ := V.slice hd x
  have hu := S.scaled hd hJ (U := U) rfl M (standard j)
  obtain ⟨C,hC,hb⟩ := ref_trace_bound hd hv hD hR M
  have hh := H.rate.const_mul (B+C)
  rw [mul_zero] at hh
  apply abs_nonpos_iff.mp
  refine le_of_tendsto_of_tendsto hu.abs hh ?_
  filter_upwards [V.pos,S.short hd,S.view.center,H.member,H.pos,H.small.eventually hb,
    H.small.eventually (smoothN hR.1),V.zero.eventually (Iio_mem_nhds zero_lt_one)]
    with i hi hr hy hs hc he hs' ht
  rw [abs_mul,abs_of_pos (mul_pos (pow_pos hi M) hc)]
  have hle := (cov_le d (restrict d (error R A h i) (h i*r i)) M (b' i) (fun _ => j)).trans
    (restrict_bound hd (fun z hz => hs'.2 z (subset_closure hz)) hs hy hr
      (le_of_lt ht) (he _ hy _ hr) hC)
  refine (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ h i^M*c i)).trans_eq ?_
  have hpow : h i ^ (1+m₀ M θ) = h i^M * h i^(1-θ*M) := by
    rw [show 1+m₀ M θ = M+(1-θ*M) by unfold m₀; ring,Real.rpow_add hi,Real.rpow_natCast]
  rw [hpow]; ring

lemma limit_lap (x : E N) :
    Lap (limF U (sample a h c (error R A h))) x =
    (limF U (state d a h A) x + limF U (state d a h (R ∘ h)) x) *
      limF U (sample a h c (error R A h)) x := by
  have hJ := H.jets V hd hR
  have hu := ((V.state_jets hd H.member).bdd.lim x).add ((V.ref_jets hd hR).bdd.lim x)
  have hr := (H.small_force hR).value
    (b := fun i => a i+h i • x) ((V.inside hd ‖x‖).mono fun _ hi => subset_closure (hi _ le_rfl))
  have ht := (hu.mul (hJ.bdd.lim x)).add hr
  rw [add_zero] at ht
  refine tendsto_nhds_unique (hJ.laplacian x) (ht.congr' ?_)
  filter_upwards [V.inside hd ‖x‖,H.member,H.small.eventually (smoothN hR.1)] with i hi hu hv
  rw [error_lap (t := fun _ => 1) hd (one_mul _).symm hu.1 hv.1 (hi x le_rfl)]
  simp only [scaled,state,one_div,one_mul,one_pow,mul_one]
  rfl

end Excess


lemma no_excess (H : Excess U d D' R B M θ h c A b)
    (hd : Geometry d) (hv : Calibrated v) (hD : Label d D') (hR : Reference v d D' R)
    (ho : Orders M θ) : False := by
  obtain ⟨a,y,r,s,V,ht,he⟩ := central_scale hd H.small (H.peak.mono fun _ h => h.1)
    (H.bounded_gap hd hR)
  let f := limF U (sample a h c (error R A h))
  have hj := H.jets V hd hR
  have hs : ContDiff ℝ 2 (trace (d.normal y) f) := (trace_smooth hj.smooth _).of_le (by simp)
  have hb : ∀ t, |trace (d.normal y) f t| ≤ 1 := fun t => H.limit_bounded V hd hR _
  have hz : trace (d.normal y) f = 0 := by
    apply normal_null hd hv hD V.base hs hb
    intro t
    rw [← (H.tangent V hd hR hv hD).lap (normal_norm hd V.base) hj.smooth t]
    have hu := H.limit_lap V hd hR (t • d.normal y)
    have hw := V.profile hd hv ho hD H.member H.sign t
    have hr := V.reference_trace hd hR (V.ref_jets hd hR) t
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

end Corner.Zoom

