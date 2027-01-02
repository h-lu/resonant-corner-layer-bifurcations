module
public import Resonant.Folds.Tests

@[expose] public noncomputable section
namespace Corner.Folds
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical Nonlinear
open scoped ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {N : ℕ}
variable {B : Base N} {x y : E N} {f g : Field N} {u v w : X B} {h a : ℝ}
variable {φ : Field N} {μ : ℝ} {z : X B}
variable {K U : Set (E N)}


def FirstOrder (u : X B) := ∃ f : Field N, ContDiff ℝ 1 f ∧ ∀ x : B.d.closed, f x = u x

lemma eqn_first (ha : 0 < a) (he : eqn a u z = 0) : FirstOrder u :=
  first_rep ha (sub_eq_zero.mp he)

lemma ker_field (ha : 0 < a) (hu : FirstOrder u) (hv : L a u v = 0) :
    ∃ φ, ClassicalField B.d φ ∧ (∀ x : B.d.closed, φ x = v x) ∧
    ∀ x : B.d.closed, -a * Lap φ x + 2 * (u x - B.d.p x) * v x = 0 := by
  obtain ⟨f,hf,h⟩ := hu
  obtain ⟨φ,hφ,hφ',he⟩ := eigen_field ha (u := u) (v := v) (μ := 0)
    (fun _ _ => hf.contDiffAt) h (by simpa using hv)
  exact ⟨φ,hφ,hφ',fun x => by simpa only [h,hφ',zero_mul] using he x⟩

lemma vanish (ha : 0 < a) (hu : FirstOrder u) (hv : L a u v = 0)
    (ho : IsOpen U) (hU : U ⊆ B.d.Ω) (hne : U.Nonempty)
    (hz : ∀ x : B.d.closed, ↑x ∈ U → v x = 0) : v = 0 := by
  obtain ⟨φ,hφ,hφ',he⟩ := ker_field ha hu hv
  let W : Field N := fun x => 2*(extn u x-B.d.p x)/a
  have hcont : ContinuousOn W B.d.Ω :=
    (continuousOn_const.mul (((extn_cont u).mono subset_closure).sub
      (show ContinuousOn B.d.p B.d.Ω from fun x hx =>
        (B.ok.mean_smooth _ (subset_closure hx)).continuousAt.continuousWithinAt))).div_const _
  have hz' : EqOn φ 0 B.d.Ω := by
    apply UC.propagation _ B.ok.isOpen B.ok.2.1.2.2.1.isPreconnected _ _ hcont
      (fun x hx => hφ.1 x (subset_closure hx))
    · intro x hx
      let y : B.d.closed := ⟨x,subset_closure hx⟩
      change -Lap φ y + 2*(extn u y - B.d.p y)/a * φ y = 0
      rw [extn_apply,hφ']
      field_simp
      linarith only [he y]
    · refine ⟨U,ho,hne,hU,fun x hx => ?_⟩
      exact (hφ' ⟨x,subset_closure (hU hx)⟩).trans (hz _ hx)
  ext x
  exact (hφ' x).symm.trans (close_eq (classical_cont hφ) 0 (fun _ hx => hz' hx) x)

lemma nonvanish_open (ha : 0 < a) (hu : FirstOrder u) (hv : L a u v = 0)
    (ho : IsOpen U) (hU : U ⊆ B.d.Ω) (hne : U.Nonempty) (hn : v ≠ 0) :
    ∃ T, IsOpen T ∧ T ⊆ U ∧ T.Nonempty ∧ ∀ x : B.d.closed, ↑x ∈ T → v x ≠ 0 := by
  have ht : ¬ ∀ x : B.d.closed, ↑x ∈ U → v x = 0 :=
    fun h => hn (vanish ha hu hv ho hU hne h)
  push Not at ht
  obtain ⟨x,hx,hx'⟩ := ht
  have he : ∀ᶠ y in 𝓝 (x:E N), y ∈ U ∧ extn v y ≠ 0 :=
    (ho.eventually_mem hx).and ((atΩ v (hU hx)).eventually_ne (by simpa using hx'))
  obtain ⟨T,ht,hT,hxT⟩ := _root_.mem_nhds_iff.mp he
  exact ⟨T,hT,fun y hy => (ht hy).1,⟨_,hxT⟩,fun y hy => by simpa using (ht hy).2⟩

lemma vanish_product (ha : 0 < a) (hu : FirstOrder u)
    (hv : L a u v = 0) (hw : L a u w = 0)
    (ho : IsOpen U) (hU : U ⊆ B.d.Ω) (hne : U.Nonempty) (hn : v ≠ 0)
    (hz : ∀ x : B.d.closed, ↑x ∈ U → (v*w) x = 0) : w = 0 := by
  obtain ⟨T,hT,hsub,hne',h⟩ := nonvanish_open ha hu hv ho hU hne hn
  exact vanish ha hu hw hT (hsub.trans hU) hne' fun x hx =>
    (mul_eq_zero.mp (hz x (hsub hx))).resolve_left (h x hx)

lemma diff_kernel (h : eqn a u z = 0) (h' : eqn a w z = 0) :
    L a ((2:ℝ)⁻¹ • (u+w)) (u-w) = 0 := by
  rw [eqn_explicit] at h h'
  rw [L_explicit,D,map_sub,show u - w - (S B u - S B w) = D u - D w by unfold D; abel,
    smul_sub,← map_smul]
  have he : (2:ℝ) • (((2:ℝ)⁻¹ • (u+w) - mean B) * (u-w)) =
      ((u-mean B)^2 - (gap B+z)^2) - ((w-mean B)^2 - (gap B+z)^2) := by
    ext x
    simp only [ContinuousMap.smul_apply,ContinuousMap.mul_apply,ContinuousMap.sub_apply,
      ContinuousMap.add_apply,ContinuousMap.pow_apply,smul_eq_mul]
    ring
  rw [he,map_sub]
  exact (show _ = (a • D u + S B ((u-mean B)^2 - (gap B+z)^2)) -
    (a • D w + S B ((w-mean B)^2 - (gap B+z)^2)) by abel).trans (by rw [h,h',sub_zero])

lemma sol_eq (ha : 0 < a) (h : eqn a u z = 0) (h' : eqn a w z = 0)
    (ho : IsOpen U) (hU : U ⊆ B.d.Ω) (hne : U.Nonempty)
    (hz : ∀ x : B.d.closed, ↑x ∈ U → u x = w x) : u = w := by
  obtain ⟨f,hf,hf'⟩ := eqn_first ha h
  obtain ⟨g,hg,hg'⟩ := eqn_first ha h'
  have hr : FirstOrder ((2:ℝ)⁻¹ • (u+w)) :=
    ⟨fun x => (2:ℝ)⁻¹ * (f x + g x),contDiff_const.mul (hf.add hg),fun x => by simp [hf',hg',mul_add]⟩
  exact sub_eq_zero.mp <| vanish ha hr (diff_kernel h h') ho hU hne fun x hx =>
    sub_eq_zero.mpr (hz x hx)



lemma equal_by_kernel {v' : X B} (ha : 0 < a) (h : eqn a u z = 0) (h' : eqn a w z = 0)
    (hv : L a u v = 0) (hv' : L a w v' = 0) (hn : v ≠ 0)
    (ho : IsOpen U) (hU : U ⊆ B.d.Ω) (hne : U.Nonempty)
    (hz : ∀ x : B.d.closed, ↑x ∈ U → v x = v' x) : u = w := by
  obtain ⟨T,hT,hsub,hne',hn'⟩ := nonvanish_open ha (eqn_first ha h) hv ho hU hne hn
  obtain ⟨f,_,hf,he⟩ := ker_field ha (eqn_first ha h) hv
  obtain ⟨g,_,hg,he'⟩ := ker_field ha (eqn_first ha h') hv'
  apply sol_eq ha h h' hT (hsub.trans hU) hne'
  intro x hx
  have heq : f =ᶠ[𝓝 (x:E N)] g := by
    filter_upwards [ho.mem_nhds (hsub hx)] with y hy
    let p : B.d.closed := ⟨y,subset_closure (hU hy)⟩
    exact (hf p).trans ((hz p hy).trans (hg p).symm)
  have hh := he x
  rw [UC.lap_congr heq,hz x (hsub hx)] at hh
  apply mul_right_cancel₀ (show v' x ≠ 0 from hz x (hsub hx) ▸ hn' x hx)
  linarith only [he' x,hh]

end Corner.Folds

