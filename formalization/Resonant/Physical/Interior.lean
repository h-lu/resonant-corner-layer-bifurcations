module
public import Resonant.Physical.Form
public import Resonant.Elliptic.Interior

/-! Exact conversion of the physical eigen-equation on the open domain
to a Neumann problem with a scalar potential. -/
@[expose] public noncomputable section
namespace Corner.Physical
open MeasureTheory Filter Set Topology Metric TauCeti TauCeti.PDE Elliptic
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
variable {N : ℕ} {d : Data N} {b : Field N} {U : Family N} {h l : ℝ} {c : Line}

def potential (d : Data N) (U : Family N) (h : ℝ) (b : Field N) (l : ℝ) (x : E N) :=
  (Z d U h x - l / b x ^ 2) / h^2

lemma id_bilinear (v w : E N) : matrixBilinearForm (1 : Mat N) v w = ⟪w,v⟫ := by
  rw [matrixBilinearForm_one_apply,EuclideanSpace.inner_eq_star_dotProduct]
  simp

namespace Setup
variable (s : Setup d U h b c)
include s
lemma potential_c2 (l : ℝ) (x) (hx : x ∈ d.closed) :
    ContDiffAt ℝ 2 (potential d U h b l) x := by
  have hz : ContDiffAt ℝ 2 (Z d U h) x := (contDiffAt_const.mul ((s.reg x hx).sub
    ((s.geom.mean_smooth x hx).of_le (by simp)))).div_const _
  exact (hz.sub (contDiffAt_const.div (((s.sm x hx).of_le (by simp)).pow 2)
    (pow_ne_zero _ (s.bp x hx).ne'))).div_const _

lemma potential_bdd (l : ℝ) : ∃ C, ∀ x ∈ d.Ω, ‖potential d U h b l x‖ ≤ C := by
  obtain ⟨C,hC⟩ := s.geom.compact.exists_bound_of_continuousOn
    (show ContinuousOn (potential d U h b l) d.closed from
      fun x hx => (s.potential_c2 l x hx).continuousAt.continuousWithinAt)
  exact ⟨C,fun x hx => hC x (subset_closure hx)⟩

lemma mass_int (v w : Space s.geom) :
    Integrable (fun x => c h / (b x)^2 * W1p.value v x * W1p.value w x)
      (volume.restrict d.Ω) := by
  have hm : MemLp (fun x => c h / b x ^ 2 * W1p.value v x) 2 (volume.restrict d.Ω) :=
    (boundedLp s.geom (f := fun x => c h / b x ^ 2)
      (continuousOn_const.div (s.b_cont.pow _) fun x hx => pow_ne_zero _ (s.bp x hx).ne')).mul
        (Lp.memLp _)
  exact hm.integrable_mul (Lp.memLp _)

lemma energy_conversion (l : ℝ) (v w : Space s.geom) :
    c h * h^2 * energyFormH1 (fun _ => 1) 0 (potential d U h b l) v w =
      c h * s.Q v w - l * ⟪s.K v,s.K w⟫ := by
  have hq := ((int_inner (d := d) (Lp.memLp (W1p.gradient v)) (Lp.memLp (W1p.gradient w))).const_mul
    (h^2)).add (s.int_pot (Lp.memLp (W1p.value v)) (Lp.memLp (W1p.value w)))
  rw [s.Q_integral (rep v) (rep w),s.K_mass (rep v) (rep w),weighted,energyFormH1_def]
  simp only [jet,Pi.zero_apply]
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul]
  refine Eq.trans ?_ (integral_sub (hq.const_mul (c h)) ((s.mass_int v w).const_mul l))
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem s.geom.isOpen.measurableSet] with x hx
  have hp := s.pos.ne'
  have hb := (s.bp x (subset_closure hx)).ne'
  simp [EuclideanSpace.inner_eq_star_dotProduct,potential]
  field_simp
  ring

lemma point_equation (l : ℝ) (u : Field N) (x) (hx : x ∈ d.Ω)
    (he : Lap u x = potential d U h b l x * u x) :
    Tphys d U b h u x = l * u x := by
  have hp := s.pos.ne'
  have hb := (s.bp x (subset_closure hx)).ne'
  rw [Tphys,P,Lin,he,potential,Z]
  field_simp
  ring

end Setup

namespace Setup.Eigen
variable {s : Setup d U h b c} {v : Space s.geom}

lemma neumann (he : s.Eigen l v) (w : Space s.geom) :
    energyFormH1 (fun _ => 1) 0 (potential d U h b l) v w = 0 := by
  refine (mul_eq_zero.mp ?_).resolve_left (mul_ne_zero s.cp.ne' (pow_ne_zero 2 s.pos.ne'))
  rw [s.energy_conversion,he,sub_self]

lemma interior (he : s.Eigen l v) :
    ContDiffOn ℝ 2 (precise v) d.Ω ∧
    (∀ x ∈ d.Ω, Tphys d U b h (precise v) x = l * precise v x) ∧
    Represents v (fieldJet (precise v)) := by
  have hs : ContDiffOn ℝ 1 (potential d U h b l) d.Ω := fun x hx =>
    ((s.potential_c2 l x (subset_closure hx)).of_le (by decide)).contDiffWithinAt
  obtain ⟨hd,hl,hg⟩ := interior_classical (u := v) s.geom.nontrivialDim hs
    (s.potential_bdd l) (fun w => he.neumann w)
  exact ⟨hd,fun x hx => s.point_equation _ _ _ hx (hl x hx),ae_precise v,hg⟩

end Setup.Eigen
end Corner.Physical
