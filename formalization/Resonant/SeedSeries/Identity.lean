module
public import Resonant.SeedSeries.Front

@[expose] public noncomputable section
namespace Corner.SeedSeries
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {N n m k l i j : ℕ} {v : Normal} {R U : Family N} {a b c s r t h I : ℝ}
  {x y : E N} {f g u w χ : Line} {p q z : Field N} {O K : Set (E N)}
  {Y Z F G : E N → Line} {W : Coeff N}
open Shell ShellInvariant
variable {S T P : Field N → Prop} {J : Retraction v}
open NormalODE
variable {ρ : Field N}
variable {D : Built v (0 : Field N) R} {B : Built v (seed N k I χ) U}
  {H : Built v p U}

lemma Front.limit (hy : Front O m Y f) (ho : Patch O) (hN : 3 ≤ N) (s : ℝ) :
    Tendsto (fun t : ℝ => Y ((1+t) • pole N) s / t^m) (𝓝[>] 0) (𝓝 (f s)) := by
  have he := (hy.higher.limit ho hN s).add_const (f s)
  rw [zero_add] at he
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have hp := Harmonic.pole_mem (N := N) (by omega)
  simp only [Pi.sub_apply,head,tensor,Pi.smul_apply,smul_eq_mul,term_val,
    quad_ray hp (by positivity : 0 < 1+t),quad_pole hN,rho,norm_smul,unit_iff.mp hp,
    Real.norm_of_nonneg (by positivity : 0 ≤ 1+t),mul_one,add_sub_cancel_left]
  field_simp
  ring

lemma Front.unique (hy : Front O m Y f) (hz : Front O m Y g)
    (ho : Patch O) (hN : 3 ≤ N) : f = g :=
  funext fun s => tendsto_nhds_unique (hy.limit ho hN s) (hz.limit ho hN s)

lemma Front.invert (hz : Front O m (applyA v Y) g) (J : Retraction v) (ho : Patch O)
    (hv : Admissible v.lower) (hN : 3 ≤ N) (hy : ∀ x ∈ O, Admissible (Y x)) :
    Front O m Y (J.inv g) ∧ A v.lower (J.inv g) = g := by
  have h₁ := (hz.solve J).congr (solve_actual J hy (fun _ _ => rfl))
  exact ⟨h₁,(h₁.image ho hv).unique hz ho hN⟩

lemma Front.mixed (hy : Front O (m+1) Y f) (ho : Patch O) :
    Front O m (RefBuild.mixed rho Y) ((2*((m+1:ℕ):ℝ)) • deriv f) := by
  have h₁ := (hy.total ho).reg ho.isOpen
  have h₂ := (front_atom ho hy.good (m+1)).reg ho.isOpen
  have h₃ := Tier.mix hy.higher ho ho.free
  have h₄ := mix_top ho ho.free (Quad.basic ho).smooth hy.good m
  refine ⟨hy.good.der.smul _,(h₃.add h₄).congr fun x hx => ?_⟩
  rw [Pi.add_apply,mixed_sub ho h₁ h₂ hx,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply]
  unfold head
  abel

lemma Front.slow (hy : Front O (m+2) Y f) (ho : Patch O) :
    Front O m (RefBuild.slow Y) ((((m+2:ℕ):ℝ)*((m+1:ℕ):ℝ)) • f) := by
  have h₁ := (hy.total ho).reg ho.isOpen
  have h₂ := (front_atom ho hy.good (m+2)).reg ho.isOpen
  have h₃ := Tier.lap hy.higher ho ho.free
  have h₄ := lap_top ho ho.free (Quad.basic ho).smooth hy.good m
  refine ⟨hy.good.smul _,(h₃.add h₄).congr fun x hx => ?_⟩
  rw [Pi.add_apply,slow_sub h₁ h₂ hx,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply]
  unfold head
  abel

end Corner.SeedSeries
