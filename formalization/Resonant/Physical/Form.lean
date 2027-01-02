module
public import Resonant.Physical.Mass
public import Resonant.Physical.Green

/-! Real energy forms, their integral representations and the uniform
coercivity inequality for a fixed physical operator after a scalar shift. -/
@[expose] public noncomputable section
namespace Corner.Physical
open MeasureTheory Filter Set Topology Metric
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
variable {N : ℕ} {d : Data N} {b : Field N} {U : Family N} {h l a : ℝ} {c : Line}

def dotPair {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] :
    X →L[ℝ] X →L[ℝ] ℝ := innerSL ℝ

def formAdd {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (a b : ℝ)
    (P Q : X →L[ℝ] X →L[ℝ] ℝ) : X →L[ℝ] X →L[ℝ] ℝ :=
  a • P + b • Q

namespace Setup
variable (s : Setup d U h b c)

def Q : Space s.geom →L[ℝ] Space s.geom →L[ℝ] ℝ :=
  formAdd (h^2) 1 (dotPair.bilinearComp (G s.geom) (G s.geom))
    (dotPair.bilinearComp ((mult s.geom s.z_cont).comp (J s.geom)) (J s.geom))

def B (a : ℝ) : Space s.geom →L[ℝ] Space s.geom →L[ℝ] ℝ :=
  formAdd (c h) a s.Q (dotPair.bilinearComp s.K s.K)

def Eigen (l : ℝ) (v : Space s.geom) :=
  ∀ w : Space s.geom, c h * s.Q v w = l * ⟪s.K v,s.K w⟫

variable {v w : Space s.geom} {f g : PhysicalJet N}

lemma Q_apply (v w : Space s.geom) : s.Q v w = h^2 * ⟪G s.geom v,G s.geom w⟫ +
    ⟪mult s.geom s.z_cont (J s.geom v), J s.geom w⟫ := by
  conv_rhs => rhs; rw [← one_mul ⟪_,_⟫]
  rfl

lemma B_apply (a : ℝ) (v w : Space s.geom) :
    s.B a v w = c h * s.Q v w + a * ⟪s.K v,s.K w⟫ := rfl

include s in
lemma int_pot {F W : Field N} (hf : MemLp F 2 (volume.restrict d.Ω))
    (hw : MemLp W 2 (volume.restrict d.Ω)) :
    Integrable (fun x => Z d U h x * F x * W x) (volume.restrict d.Ω) :=
  (show MemLp (fun x => Z d U h x * F x) 2 (volume.restrict d.Ω) from
    (boundedLp s.geom s.z_cont).mul hf).integrable_mul hw

lemma pot_ae (hv : Represents v f) (hw : Represents w g) :
    ⟪mult s.geom s.z_cont (J s.geom v),J s.geom w⟫ =
      ∫ x in d.Ω, Z d U h x * f.val x * g.val x := by
  rw [J_val,J_val]
  exact inner_ae (mult_ae s.geom s.z_cont hv.1) hw.1

lemma Q_integral (hv : Represents v f) (hw : Represents w g) :
    s.Q v w = ∫ x in d.Ω, h^2 * ⟪f.grad x,g.grad x⟫ + Z d U h x * f.val x * g.val x := by
  rw [s.Q_apply,s.pot_ae hv hw,integral_add
    ((int_inner hv.sobolev.2.1 hw.sobolev.2.1).const_mul (h^2))
    (s.int_pot hv.sobolev.1 hw.sobolev.1),integral_const_mul,G_val,G_val,L2.inner_def]
  congr 2
  exact integral_congr_ae (by
    filter_upwards [hv.2,hw.2] with x hx hy
    rw [hx,hy])

lemma Q_plain (v w : Space s.geom) : s.plain.Q v w = s.Q v w := rfl

lemma Q_symm (v w : Space s.geom) : s.Q v w = s.Q w v := by
  rw [s.Q_apply,s.Q_apply,real_inner_comm (G s.geom v),s.pot_ae (rep v) (rep w),
    s.pot_ae (rep w) (rep v)]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun x => by ring)

lemma B_symm (a : ℝ) (v w : Space s.geom) : s.B a v w = s.B a w v := by
  rw [s.B_apply,s.B_apply,s.Q_symm v,real_inner_comm (s.K v)]

lemma eigen_iff (a : ℝ) : s.Eigen l v ↔
    ∀ w, s.B a v w = (l+a) * ⟪s.K v,s.K w⟫ := by
  simp only [Eigen,s.B_apply,add_mul,add_left_inj]

lemma weak_iff (hv : Represents v f) : WeakMode d U b c h l f ↔
    ⟪s.K v,s.K v⟫ = 1 ∧ s.Eigen l v := by
  rw [WeakMode, and_iff_right hv.sobolev,s.K_mass hv hv]
  refine and_congr_right fun _ => ⟨fun hh w => ?_,?_⟩
  · rw [s.Q_symm v w,s.Q_integral (rep w) hv,real_inner_comm,s.K_mass (rep w) hv]
    exact hh _ (rep w).sobolev
  · intro hh g hg
    obtain ⟨w,hw⟩ := represent s.geom hg
    rw [neumannForm,← s.Q_integral hw hv,s.Q_symm,hh,real_inner_comm,s.K_mass hw hv]

def Shift (_s : Setup d U h b c) (a : ℝ) := ∀ x ∈ d.closed, 1 ≤ Z d U h x + a / (b x)^2

include s in
lemma shift_exists : ∃ a, s.Shift a := by
  have hcont : ContinuousOn (fun x => (1 - Z d U h x) * (b x)^2) d.closed :=
    (continuousOn_const.sub s.z_cont).mul (s.b_cont.pow 2)
  obtain ⟨a,ha⟩ := s.geom.compact.exists_bound_of_continuousOn hcont
  refine ⟨a,fun x hx => ?_⟩
  have hh := (le_abs_self _).trans (ha x hx)
  rw [← sub_le_iff_le_add',le_div_iff₀ (sq_pos_of_pos (s.bp x hx))]
  exact hh

lemma shifted_potential (hs : s.Shift a) (v : Space s.geom) :
    c h * ‖J s.geom v‖^2 ≤ c h * ⟪mult s.geom s.z_cont (J s.geom v),J s.geom v⟫ +
      a * ⟪s.K v,s.K v⟫ := by
  let w := jet v
  have hm : MemLp w.val 2 (volume.restrict d.Ω) := (rep v).sobolev.1
  have hm' : MemLp (fun x => c h / b x ^ 2 * w.val x) 2 (volume.restrict d.Ω) :=
    (boundedLp s.geom (f := fun x => c h / b x ^ 2)
      (continuousOn_const.div (s.b_cont.pow _) fun x hx => pow_ne_zero _ (s.bp x hx).ne')).mul hm
  have hi : Integrable (fun x => c h / b x ^ 2 * w.val x * w.val x) (volume.restrict d.Ω) :=
    hm'.integrable_mul hm
  have hv : ⇑(J s.geom v) =ᵐ[volume.restrict d.Ω] w.val := by rw [J_val]; exact (rep v).1
  rw [← real_inner_self_eq_norm_sq,inner_ae hv hv,s.pot_ae (rep v) (rep v),
    s.K_mass (rep v) (rep v),weighted,Pairing,← integral_const_mul,
    ← integral_const_mul,← integral_const_mul,← integral_add ((s.int_pot hm hm).const_mul (c h))
      (hi.const_mul a)]
  refine integral_mono_ae ((hm.integrable_mul hm).const_mul _) (((s.int_pot hm hm).const_mul
    (c h)).add (hi.const_mul a)) ?_
  filter_upwards [ae_restrict_mem s.geom.isOpen.measurableSet] with x hx
  change c h * (w.val x * w.val x) ≤ c h * (Z d U h x * w.val x * w.val x) +
    a * (c h / b x^2 * w.val x * w.val x)
  have ht := mul_le_mul_of_nonneg_right (hs x (subset_closure hx))
    (mul_nonneg s.cp.le (sq_nonneg (w.val x)))
  convert ht using 1 <;> ring

set_option maxHeartbeats 650000 in
lemma coercive (hs : s.Shift a) : IsCoercive (s.B a) := by
  refine ⟨c h * min 1 (h^2),mul_pos s.cp (lt_min one_pos (sq_pos_of_pos s.pos)),fun v => ?_⟩
  rw [mul_assoc,← sq,norm_sq,s.B_apply,s.Q_apply,real_inner_self_eq_norm_sq]
  have h₁ := mul_le_mul_of_nonneg_right (min_le_left 1 (h^2)) (sq_nonneg ‖J s.geom v‖)
  have h₂ := mul_le_mul_of_nonneg_right (min_le_right 1 (h^2)) (sq_nonneg ‖G s.geom v‖)
  nlinarith only [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) s.cp.le,s.shifted_potential hs v]

end Setup
end Corner.Physical
