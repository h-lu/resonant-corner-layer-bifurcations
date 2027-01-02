module
public import Resonant.Physical.Tangency

@[expose] public noncomputable section
namespace Corner.RefBuild
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open Physical
variable {p q : Field N} {z n u : E N} {s t a b : ℝ} {K S : Set (E N)}

lemma wall_compact (hd : Geometry d) : IsCompact (frontier d.Ω) :=
  hd.compact.of_isClosed_subset isClosed_frontier frontier_subset_closure

lemma wall_nonempty (hd : Geometry d) : (frontier d.Ω).Nonempty := by
  let : NeZero N := ⟨Nat.ne_of_gt hd.nontrivialDim⟩
  by_contra! he
  have h := (isClopen_iff.mp (isClopen_iff_frontier_eq_empty.mpr he)).resolve_left
    hd.interior_nonempty.ne_empty
  have hc : IsCompact (univ : Set (E N)) := by simpa [Data.closed,h] using hd.compact
  exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace (E N)))
    ⟨hc⟩

def inward (d : Data N) (x : E N) :=
  -Classical.epsilon (fun n => Outward d.Ω x n)

lemma inward_out (hd : Geometry d) (hx : x ∈ frontier d.Ω) : Outward d.Ω x (-inward d x) := by
  rw [inward,neg_neg]
  exact Classical.epsilon_spec (hd.domain.2.2.2 x hx)

def into (p : Field N) (x : E N) := -(‖gradient p x‖⁻¹ • gradient p x)

structure Defines (d : Data N) (p : Field N) (x : E N) : Prop where
  diff : DifferentiableAt ℝ p x
  zero : p x = 0
  nz : gradient p x ≠ 0
  sign : ∀ᶠ y in 𝓝 x, y ∈ d.Ω ↔ p y < 0

lemma wall_def (hd : Geometry d) (hx : x ∈ frontier d.Ω) :
    ∃ p : Field N, ContDiffAt ℝ ∞ p x ∧ Defines d p x := by
  obtain ⟨p,hp,hz,hn,hs,_⟩ := inward_out hd hx
  exact ⟨p,hp, hp.differentiableAt (by simp),hz,hn,hs⟩

lemma Defines.same (hp : Defines d p x) (hq : Defines d q x) : into p x = into q x := by
  have hs := (hp.sign.and hq.sign).mono fun _ h => h.1.symm.trans h.2
  have hn := grad_dir_pos hq.nz
  let c := fderiv ℝ p x (gradient q x) / fderiv ℝ q x (gradient q x)
  have hc : 0 ≤ c := div_nonneg (nonneg_of_mul_nonneg_left
    (same_defining_sign hp.diff hq.diff hp.zero hq.zero hs _) hn) hn.le
  have he : gradient p x = c • gradient q x := by
    apply ext_inner_right ℝ
    intro v
    have ht := same_tangent hp.diff hq.diff hp.zero hq.zero hq.nz hs
      (v := v - (fderiv ℝ q x v / fderiv ℝ q x (gradient q x)) • gradient q x)
      (by rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hn.ne',sub_self])
    rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at ht
    rw [real_inner_smul_left,inner_gradient_left,inner_gradient_left,ht]
    unfold c
    ring
  have hcn : c ≠ 0 := fun h => hp.nz (by rw [he,h,zero_smul])
  rw [into,into,he,norm_smul,Real.norm_of_nonneg hc,smul_smul,mul_inv_rev,
    mul_assoc,inv_mul_cancel₀ hcn,mul_one]

lemma Defines.inward_eq (hp : Defines d p x) (hd : Geometry d) (hx : x ∈ frontier d.Ω) :
    inward d x = into p x := by
  obtain ⟨q,hq,hz,hn,hs,he⟩ := inward_out hd hx
  have hh : Defines d q x := ⟨hq.differentiableAt (by simp),hz,hn,hs⟩
  exact (neg_eq_iff_eq_neg.mp he).trans (hh.same hp)

lemma inward_eq (hd : Geometry d) (hx : x ∈ frontier d.Ω) (hn : Outward d.Ω x n) :
    inward d x = -n := by
  obtain ⟨p,hp,hz,hn,hs,rfl⟩ := hn
  exact Defines.inward_eq ⟨hp.differentiableAt (by simp),hz,hn,hs⟩ hd hx

lemma into_norm (hn : gradient p x ≠ 0) : ‖into p x‖ = 1 := by
  rw [into,norm_neg,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀
    (norm_ne_zero_iff.mpr hn)]

lemma inward_norm (hd : Geometry d) (hx : x ∈ frontier d.Ω) : ‖inward d x‖ = 1 := by
  obtain ⟨_,_,hp⟩ := wall_def hd hx
  rw [hp.inward_eq hd hx,into_norm hp.nz]

lemma into_reg {k : ℕ∞ω} (hf : ContDiffAt ℝ (k+1) p x) (hn : gradient p x ≠ 0) :
    ContDiffAt ℝ k (into p) x := by
  have hg := hf.gradient_right (m := k) le_rfl
  exact (((hg.norm ℝ hn).inv (norm_ne_zero_iff.mpr hn)).smul hg).neg

lemma into_strict (hp : Defines d p x) : fderiv ℝ p x (into p x) < 0 := by
  rw [into,map_neg,map_smul,smul_eq_mul,neg_neg_iff_pos]
  exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hp.nz)) (grad_dir_pos hp.nz)


lemma Defines.around (hp : Defines d p x) (hd : Geometry d) (hf : ContDiffAt ℝ ∞ p x) :
    ∀ᶠ y in 𝓝 x, (y ∈ frontier d.Ω ↔ p y = 0) ∧
      (y ∈ frontier d.Ω → Defines d p y) := by
  have ht := (hf.gradient_right (by simp : (0:ℕ∞ω)+1 ≤ ∞)).continuousAt.eventually_ne hp.nz
  filter_upwards [hp.sign.eventually_nhds,
    (hf.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp),ht] with y hy hf hn
  have hd' := hf.differentiableAt (by simp)
  have hz (hm : y ∈ frontier d.Ω) : p y = 0 := by
    rw [hd.isOpen.frontier_eq] at hm
    refine le_antisymm ?_ (not_lt.mp (mt hy.self_of_nhds.mpr hm.2))
    by_contra! h
    obtain ⟨z,hz,hz'⟩ := mem_closure_iff_nhds.mp hm.1 _
      (hy.and (hd'.continuousAt.eventually (lt_mem_nhds h)))
    exact (hz.1.mp hz').not_ge (le_of_lt hz.2)
  exact ⟨⟨hz,fun he => defining_frontier hd hd' he hn hy⟩,fun hm => ⟨hd',hz hm,hn,hy⟩⟩

end Corner.RefBuild
