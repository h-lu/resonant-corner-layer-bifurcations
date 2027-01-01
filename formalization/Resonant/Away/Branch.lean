module
public import Resonant.Away.Absorb
public import Resonant.Reduce.Regular

@[expose] public noncomputable section
namespace Corner.Away
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open Physical Nonlinear Folds Up
variable {ι : Type} {R : Regime ι} {n k : ℕ} {b : Bool} {B : Base N}
    {u v w f g : ι → X B} {c : ι → ℝ}
open Reduce
variable {U : Family N} {D' : Set (E N)} {a L' : ℝ} {V₀ : Normal}


lemma corrected {z v p : X B} (hh : 0 < h) (hφ : ClassicalField B.d (U h))
    (hz : Realizes B (U h) z) (hp : Realizes B (residual B.d U h) p)
    (he : Acts h z v (-(p + v^2))) : eqn (h^3) (z+h • v) 0 = 0 := by
  rw [eqn,sub_eq_zero,smul_add,reference_eq hh hφ hz hp,smul_comm (h^3) h,
    Acts.iff_eq.mp he,← map_smul,← map_add]
  congr 1
  ext x
  simp only [rhs,ContinuousMap.add_apply,ContinuousMap.sub_apply,
    ContinuousMap.mul_apply,ContinuousMap.pow_apply,ContinuousMap.smul_apply,
    ContinuousMap.neg_apply,V_apply,smul_eq_mul,mean_apply]
  ring

lemma smooth_exact {z : X B} (hh : 0 < h) (he : eqn (h^3) z 0 = 0) :
    ∃ ψ, Realizes B ψ z ∧ Smooth B.d.closed ψ ∧ Solves B.d h ψ := by
  have h0 : Smooth B.d.closed (0 : Field N) := fun _ _ => contDiffAt_const
  obtain ⟨φ,hφ,hr⟩ := to_solution hh h0 (u := z) he
  rw [show B.d.perturb 0 = B.d by simp [Data.perturb]] at hφ
  obtain ⟨ψ,hψ,hg⟩ := Zoom.smooth_solution B.ok hφ
  exact ⟨ψ,fun x => (hg x.2).symm.trans (hr x),hψ,
    solves_congr B.ok.isOpen hφ hg (fun x hx => (hψ x hx).of_le (by simp))⟩

lemma select_eventually {X : Type} [Nonempty X] {l : Filter ι} {P : ι → X → Prop}
    (he : ∀ᶠ i in l, ∃ x, P i x) : ∃ u : ι → X, ∀ᶠ i in l, P i (u i) := by
  choose! u hu using (fun i (hi : ∃ x, P i x) => hi)
  exact ⟨u,he.mono hu⟩

def Exact (d : Data N) (h : ℝ) (ψ : Field N) :=
  Smooth d.closed ψ ∧ Solves d h ψ ∧ Corner.Regular d h ψ ∧ LocalBranch d h ψ

lemma exact_near {z v p : X B} (hh : 0 < h) (ha : 0 < a) (hφ : ClassicalField B.d (U h))
    (hz : Realizes B (U h) z) (hp : Realizes B (residual B.d U h) p)
    (hg : Gap B.d h (U h) a) (hv : ‖v‖ < a/4) (he : Acts h z v (-(p + v^2))) :
    ∃ ψ, Realizes B ψ (z+h • v) ∧ Exact B.d h ψ := by
  obtain ⟨ψ,hψ,hs,hs'⟩ := smooth_exact hh (corrected hh hφ hz hp he)
  have hi := hg.injective hh ha hφ hz hv
  exact ⟨ψ,hψ,hs,hs',regular hh hψ hi,local_branch hs' hψ hi⟩


lemma branch (B : Base N) (hr : Reference V₀ B.d D' U) (hL : 0 < L')
    (hg : ∀ᶠ i in R.l, Gap B.d (R.h i) (U (R.h i)) (R.h i ^ L')) :
    ∃ Y : ι → Field N, (∀ᶠ i in R.l, Exact B.d (R.h i) (Y i)) ∧
      ∀ n, Spatial R true B.d n (fun i => Y i - U (R.h i)) := by
  let z := fun i => trace B (U (R.h i))
  let p := fun i => trace B (residual B.d U (R.h i))
  have hs := R.down.eventually (Zoom.smoothN hr.1)
  have hu : ∀ᶠ i in R.l, Realizes B (U (R.h i)) (z i) := hs.mono fun _ hi => trace_eq B hi.2
  have hp : ∀ᶠ i in R.l, Realizes B (residual B.d U (R.h i)) (p i) :=
    (R.down.eventually (Zoom.residual_flat hr.2.1).1).mono fun _ hi => trace_eq B (hi trivial).1
  have hc : ∀ᶠ i in R.l, ∃ w, Clipped (R.h i) L' (z i) (p i) w := by
    filter_upwards [R.pos,hs,hu,hg] with i hi hi' hui hgi
    have ha := Real.rpow_pos_of_pos hi L'
    obtain ⟨w,hw⟩ := hgi.fixed hi ha hi'.1 hui (p i)
    exact ⟨w,ha,hw⟩
  obtain ⟨w,hw⟩ := select_eventually hc
  have hj := residual_jets R hr.2.1 hp
  obtain ⟨h₀,he⟩ := unclip hL hr.2.2.1 hu (hj 0).value hw
  have hw' := correction_jets (reference_jets hr.1 hr.2.2.1 hr.2.1 hu) hj h₀
    (he.mono fun _ hi => Acts.iff_eq.mp hi)
  have h : ∀ᶠ i in R.l, ∃ ψ, Realizes B ψ (z i + R.h i • w i) ∧ Exact B.d (R.h i) ψ := by
    filter_upwards [R.pos,hs,hu,hp,hg,h₀.small L',he] with i hi hi' hui hpi hgi hwi hei
    exact exact_near hi (Real.rpow_pos_of_pos hi L') hi'.1 hui hpi hgi hwi hei
  obtain ⟨Y,hY⟩ := select_eventually h
  refine ⟨Y,hY.mono fun _ hi => hi.2,fun n => ((hw' n).smul (Cost.h R)).spatial ?_ ?_⟩
  · filter_upwards [hs,hY] with i hi hi' x hx
    exact (hi'.2.1 _ hx).sub (hi.2 _ hx)
  filter_upwards [hu,hY] with i hi hi'
  simpa only [add_sub_cancel_left] using hi'.1.sub hi

def along (S : Set ℝ) : Regime ℝ :=
  ⟨𝓝[>] 0 ⊓ 𝓟 S,id,tendsto_id.mono_left inf_le_left⟩

lemma gap_branch (hd : Geometry d) (hv : Calibrated V₀) (hD : Label d D')
    (hr : Reference V₀ d D' U) (hL : 0 < L') :
    let S := {h : ℝ | Gap d h (U h) (h^L')}
    ∃ Y : Family N, FlatOn d S Y U ∧
      (∀ᶠ h in 𝓝[>] (0:ℝ), h ∈ S → Exact d h (Y h) ∧ ProfileSign d D' (Y h)) ∧
      ∀ K : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), h ∈ S → SupLE d (Y h - U h) (h^K) := by
  intro S
  obtain ⟨Y,he,hj⟩ := branch (R := along S) ⟨d,hd⟩ hr hL
    (show ∀ᶠ h in 𝓝[>] (0:ℝ) ⊓ 𝓟 S, h ∈ S from eventually_inf_principal.mpr
      (Eventually.of_forall fun _ h => h))
  have he' : ∀ᶠ h in 𝓝[>] (0:ℝ), h ∈ S → Exact d h (Y h) := eventually_inf_principal.mp he
  have hq (j : ℕ) (K : ℝ) : ∀ᶠ h in 𝓝[>] (0:ℝ), h ∈ S → ∀ x ∈ d.closed,
      ‖iteratedFDeriv ℝ j (Y h - U h) x‖ ≤ h^K :=
    eventually_inf_principal.mp ((hj j).flat K)
  have hp (K : ℝ) : ∀ᶠ h in 𝓝[>] (0:ℝ), h ∈ S → SupLE d (Y h - U h) (h^K) := by
    filter_upwards [hq 0 K] with h hh hs x hx
    simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using hh hs x hx
  refine ⟨Y,⟨?_,fun j K _ => ⟨1,one_pos,by simpa only [one_mul] using hq j K⟩⟩,?_,hp⟩
  · filter_upwards [he',Zoom.smoothN hr.1] with h hh hs hi
    exact ⟨(hh hi).1,hs.2⟩
  filter_upwards [he',hp (1+1),Zoom.close_sign hd hv hD hr one_pos] with h hh hs hi ht
  exact ⟨hh ht,hi _ (hs ht)⟩

end Corner.Away
