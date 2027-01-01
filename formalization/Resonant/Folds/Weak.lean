module
public import Resonant.Folds.Space
public import Resonant.Outside.Interval

/-! The Neumann inverse of −Δ+1 on continuous forcing. The weak
solution has the original boundary condition and a C¹ representative
on the entire closure. -/
@[expose] public noncomputable section
namespace Corner.Folds
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical Nonlinear
open scoped ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {N : ℕ}
variable {B : Base N} {x y : E N} {f g : Field N} {u v w : X B} {h a : ℝ}

def unitOp (B : Base N) : Outside.Operator B.ok where
  k := 1
  V := fun _ => 1
  δ := 1
  kp := one_pos
  dp := one_pos
  cont := continuousOn_const
  gap := fun _ _ => le_rfl

def soh (B : Base N) : X B →L[ℝ] Space B.ok := (unitOp B).inv.comp (emb B)

lemma variational (u : X B) (z : Space B.ok) :
    ⟪G B.ok (soh B u),G B.ok z⟫ + ⟪J B.ok (soh B u),J B.ok z⟫ = ⟪emb B u,J B.ok z⟫ := by
  let A := unitOp B
  have he := A.solves (emb B u) z
  rw [A.eval] at he
  rw [inner_ae (U := J B.ok (soh B u)) (W := J B.ok z) EventuallyEq.rfl EventuallyEq.rfl]
  simpa only [A,unitOp,one_mul,soh,ContinuousLinearMap.comp_apply,Pairing] using he

lemma weak (u : X B) : WeakLap (soh B u) (fun x => J B.ok (soh B u) x - extn u x) := by
  intro z
  let w := soh B u
  have he := variational u z
  rw [inner_ae (U := J B.ok w) (W := J B.ok z) EventuallyEq.rfl EventuallyEq.rfl,
    inner_ae (emb_eq u) (W := J B.ok z) EventuallyEq.rfl,Pairing,Pairing] at he
  simp_rw [sub_mul]
  erw [integral_sub ((Lp.memLp (J B.ok w)).integrable_mul (Lp.memLp _))
    ((mem u).integrable_mul (Lp.memLp _))]
  rw [← add_sub_assoc,sub_eq_zero]
  exact he

lemma const_val (B : Base N) (a : ℝ) :
    ⇑(J B.ok ((unitOp B).inv ((unitOp B).load (const_classical B.d a)))) =ᵐ[volume.restrict B.d.Ω]
      (fun _ => a) := (unitOp B).realize _

lemma const_load (B : Base N) (a : ℝ) :
    ⇑((unitOp B).load (const_classical B.d a)) =ᵐ[volume.restrict B.d.Ω] (fun _ => a) := by
  apply ((unitOp B).load_eq _).trans
  exact Eventually.of_forall fun _ => by simp [Outside.Operator.source,unitOp,Lap]

lemma weak_bound (u : X B) :
    ∀ᵐ x ∂volume.restrict B.d.Ω, ‖J B.ok (soh B u) x‖ ≤ ‖u‖ := by
  let A := unitOp B
  have hl : ⇑(A.load (const_classical B.d (-‖u‖))) ≤ᵐ[volume.restrict B.d.Ω] ⇑(emb B u) := by
    filter_upwards [const_load B (-‖u‖),emb_eq u] with x hx hu
    rw [hx,hu]
    exact (abs_le.mp (extn_norm u x)).1
  have hr : ⇑(emb B u) ≤ᵐ[volume.restrict B.d.Ω] ⇑(A.load (const_classical B.d ‖u‖)) := by
    filter_upwards [const_load B ‖u‖,emb_eq u] with x hx hu
    rw [hx,hu]
    exact (abs_le.mp (extn_norm u x)).2
  filter_upwards [A.compare hl,A.compare hr,const_val B (-‖u‖),const_val B ‖u‖] with x hl hr ha hb
  exact abs_le.mpr ⟨ha.symm.trans_le hl,hr.trans_eq hb⟩

lemma extn_measurable (u : X B) : Measurable (extn u) := by
  classical
  have h := (extn_cont u).measurable_piecewise (g := 0) continuousOn_const B.ok.compact.measurableSet
  have he : B.d.closed.piecewise (extn u) 0 = extn u := by
    ext x
    by_cases hx : x ∈ B.d.closed <;> simp [hx,extn]
  rwa [he] at h

lemma first (u : X B) : ∃ g : Field N, ContDiff ℝ 1 g ∧
    ⇑(J B.ok (soh B u)) =ᵐ[volume.restrict B.d.Ω] g := by
  let z := soh B u
  let c := ‖u‖+1
  let F := fun x => J B.ok z x - extn u x
  let b := 2*‖u‖
  have hb : 0 ≤ b := by unfold b; positivity
  obtain ⟨w,hw,hw'⟩ := const_rep B.ok c
  have ha : ⇑(J B.ok (z+w)) =ᵐ[volume.restrict B.d.Ω] fun x => J B.ok z x + c := by
    rw [map_add]
    exact (Lp.coeFn_add ..).trans (EventuallyEq.rfl.add (val hw))
  let V := fun x => Outside.clip (-b) b (F x / (J B.ok z x + c))
  have hm : Measurable V := by
    have hm := (Lp.stronglyMeasurable (J B.ok z)).measurable
    have hu := extn_measurable u
    unfold V F Outside.clip
    fun_prop
  have hC : ∀ x, ‖V x‖ ≤ b := fun x =>
    abs_le.mpr (Outside.clip_bound (neg_le_self hb) _)
  have he : ∀ᵐ x ∂volume.restrict B.d.Ω, V x * J B.ok (z+w) x = F x := by
    filter_upwards [ha,weak_bound u] with x hx h
    change ‖J B.ok z x‖ ≤ ‖u‖ at h
    have hp : 1 ≤ J B.ok z x + c := by
      unfold c; linarith [(abs_le.mp h).1]
    have hl : |F x| ≤ b := by
      apply (abs_sub ..).trans
      simpa only [b,two_mul,Real.norm_eq_abs] using add_le_add h (extn_norm u x)
    have hg : |F x / (J B.ok z x + c)| ≤ b := by
      rw [abs_div,abs_of_pos (zero_lt_one.trans_le hp)]
      exact (div_le_self (abs_nonneg _) hp).trans hl
    rw [hx]
    unfold V Outside.clip
    rw [max_eq_left (abs_le.mp hg).1,min_eq_left (abs_le.mp hg).2,
      div_mul_cancel₀ _ (zero_lt_one.trans_le hp).ne']
  have hc : Elliptic.Bounds B.ok.openSet (fun _ => 1) V :=
    ⟨⟨1,1,TauCeti.PDE.uniformlyEllipticOn_const_one_one _⟩,aestronglyMeasurable_const,
      hm.aestronglyMeasurable,⟨b,fun x _ => hC x⟩,⟨0,(LipschitzWith.const _).lipschitzOnWith⟩⟩
  obtain ⟨g,hg,heq⟩ := global_first B.ok (z+w) hm ⟨b,hC⟩ (((weak u).offset hw').linear hc he)
  refine ⟨fun x => g x-c,hg.sub contDiff_const,?_⟩
  filter_upwards [ha,heq] with x hx hx'
  exact eq_sub_of_add_eq (hx.symm.trans hx')

end Corner.Folds
