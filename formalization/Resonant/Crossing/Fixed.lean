module
public import Resonant.Crossing.Ordered

@[expose] public noncomputable section
namespace Corner.Crossing
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open Physical Nonlinear Folds Reduce
variable {B : Base N} {f g φ : Field N} {u v w p q : X B} {U F : Family N}
    {a b c k t ε : ℝ} {i j n : ℕ} {b₀ : Line} {V : ℝ → X B}

/-- Resolvent equation for the level divided by h². -/
def Fixed (p : X B) (a : ℝ) (u : X B) := S B ((1-p)*u+a • u) = u

lemma Fixed.smul (hf : Fixed p a u) (c : ℝ) : Fixed p a (c • u) := by
  unfold Fixed
  rw [mul_smul_comm,smul_comm a c,← smul_add,map_smul,hf]

lemma Fixed.difference (hf : Fixed p a u) (hg : Fixed q b v) :
    (a-b) * pair B v u = pair B v ((p-q)*u) := by
  have he := S_symmetric ((1-q)*v+b • v) ((1-p)*u+a • u)
  rw [hf,hg,map_add,map_smul,smul_eq_mul,map_add,map_smul,add_apply,smul_apply,smul_eq_mul,
    pair_mul,sub_mul,one_mul,sub_mul,one_mul,map_sub,map_sub] at he
  rw [sub_mul p,map_sub]
  linarith

lemma normalized (hu : u ≠ 0) (hf : Fixed p a u) :
    ∃ w, ‖w‖ = 1 ∧ Fixed p a w := by
  refine ⟨_,?_,hf.smul ‖u‖⁻¹⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hu)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]

lemma Fixed.unit (hu : u ≠ 0) (hf : Fixed p a u) :
    ∃ w, pair B w w = 1 ∧ Fixed p a w := by
  let r := Real.sqrt (pair B u u)
  have hr : 0 < r := Real.sqrt_pos.mpr (pair_pos hu)
  refine ⟨_,?_,hf.smul r⁻¹⟩
  have he : r^2 = pair B u u := Real.sq_sqrt (pair_pos hu).le
  rw [map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul,← he]
  field_simp

lemma fixed_acts (hh : 0 < h) (u v : X B) (a : ℝ) :
    Fixed (pot (h^3) u) (a/h^2) v ↔ Acts h u v (a • v) := by
  rw [Fixed,Acts.iff_eq]
  have he : h^3 • ((1-pot (h^3) u)*v+(a/h^2) • v) =
      Folds.V (h^3) u*v + h • a • v := by
    ext x
    simp only [ContinuousMap.smul_apply,ContinuousMap.add_apply,ContinuousMap.mul_apply,
      ContinuousMap.sub_apply,ContinuousMap.one_apply,V_apply,pot,mean_apply,smul_eq_mul]
    field_simp
  rw [← he,map_smul]
  exact ⟨fun h' => congrArg (fun w => h^3 • w) h'.symm,
    fun h' => smul_right_injective _ (pow_ne_zero 3 hh.ne') h'.symm⟩

lemma At.fixed (hh : At B U h) (i : ℕ) :
    ∃ w, ‖w‖ = 1 ∧ Fixed (Crossing.potential B U h) (reduced B U i h) w := by
  have hn : hh.spectrum.vec i ≠ 0 := by
    intro h0
    have he := hh.spectrum.ortho i i
    simp [h0] at he
  apply normalized hn
  rw [reduced,hh.level,hh.potential,fixed_acts hh.pos]
  exact hh.spectrum.acts i

lemma At.realize (hh : At B U h) (hv : Fixed (Crossing.potential B U h) (reduced B U i h) v)
    (hn : pair B v v = 1) :
    ∃ ψ, Mode B.d h (U h) (Crossing.level B U i h) ψ ∧ ∀ x : B.d.closed, ψ x = v x := by
  rw [hh.potential,reduced,fixed_acts hh.pos] at hv
  obtain ⟨w,hw,he⟩ := hv.first hh.pos
  obtain ⟨ψ,hp,hψ,hs⟩ := hv.classical (g := fun x => Crossing.level B U i h * w x) hh.pos hh.field
    hh.spectrum.base_eq (fun _ _ => contDiffAt_const.mul hw.contDiffAt)
    (fun x => by rw [he]; rfl)
  refine ⟨ψ,⟨hp,(pair_rep (B := B) hψ hψ).symm.trans hn,fun x hx => ?_⟩,hψ⟩
  have h := hs ⟨x,subset_closure hx⟩
  simpa only [ContinuousMap.smul_apply,smul_eq_mul,← hψ] using h

end Corner.Crossing
