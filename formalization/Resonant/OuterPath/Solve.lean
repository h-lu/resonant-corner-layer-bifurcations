module
public import Resonant.OuterPath.Differentiate

@[expose] public noncomputable section
namespace Corner.OuterPath
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {N : ℕ} {d e : Data N} {x y : E N} {s t r : ℝ} {i j k m : ℕ}
    {p q g : Field N} {ι κ X Y Z : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {c : Sample.Path N} {z : ℝ × E N}
    {F : Slow N X} {G : Slow N Y} {A B : Slow N ℝ}
    {W H : Profile N} {V : Line}
variable {M : Setup N} {b : ι → Spot M.P}


namespace Waves

lemma inverse (h : Waves M W) : ∃ H, Waves M H ∧ EqualNear M (fun a => liftH (H a)) W := by
  induction h with
  | @wave p V hp hv =>
    obtain ⟨A,hA,he⟩ := hv.solve
    refine ⟨_,Waves.wave hp hA,fun c _ _ _ => .of_forall fun y => ?_⟩
    change helm (along p c y • A) = along p c y • V
    rw [helm_scale _ hA,he]
  | add _ _ hi hj =>
    obtain ⟨Y,hY,he⟩ := hi
    obtain ⟨Z,hZ,he'⟩ := hj
    refine ⟨_,hY.add hZ,EqualNear.trans ?_ (he.add he')⟩
    intro c hc z hz
    filter_upwards [hY.modes (c := c) (z := z) hc hz,hZ.modes (c := c) (z := z) hc hz]
      with y hy hw
    exact helm_add hy hw
  | congr _ he hi =>
    obtain ⟨Y,hY,hh⟩ := hi
    exact ⟨Y,hY,hh.trans he⟩

def leading (W : Profile N) : Profile N := fun a => principal (mass a) (W a)

lemma solve (h : Waves M W) (hp : Stable M A) :
    ∃ H, Waves M H ∧ EqualNear M (leading H) W ∧ ∀ c : Sample.Path N,
      c.base.d ∈ M.P.S → ∀ t x, x ∈ off c.base.d → deriv (H (c.run t) x) 0 = A (c.run t) x := by
  obtain ⟨U,hu,he⟩ := ((Waves.fixed (mass_sq_inv M)).mul h).inverse
  let f : Slow N ℝ := fun a x => deriv (U a x) 0 - A a x
  have hf : Stable M f := hu.slope.sub hp
  refine ⟨_,hu.add (Waves.wave hf (Modes.wave 1 le_rfl 0)),?_,?_⟩
  · intro c hc z hz
    have hv : along mass c z ≠ 0 := ((rate_pos c.base.valid).2 _ hz).ne'
    filter_upwards [he c hc z hz,hu.modes (z := z) (c := c) hc hz,
      ((mass_stable M).joint c hc z hz).continuousAt.eventually_ne hv] with y he hy hγ
    change helm (along U c y) = coeff (fun x => (mass (c.run y.1) x ^ 2)⁻¹) y.2 *
      along W c y at he
    change coeff (fun x => (mass (c.run y.1) x)^2) y.2 *
      helm (along U c y + along f c y • pulse 1 0) = along W c y
    rw [helm_add_kernel hy,he]
    ext
    simp only [coeff,Pi.mul_apply]
    exact mul_inv_cancel_left₀ (pow_ne_zero _ hγ) _
  intro c hc t x hx
  change deriv (U (c.run t) x + f (c.run t) x • pulse 1 0) 0 = _
  rw [slope_add_kernel ((hu.packet hc t).modes hx).self_of_nhds]
  exact sub_sub_cancel ..

end Waves


end Corner.OuterPath
