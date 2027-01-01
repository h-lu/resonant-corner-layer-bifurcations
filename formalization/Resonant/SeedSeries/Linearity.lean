module
public import Resonant.SeedSeries.Spatial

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

lemma grad_add (hp : DifferentiableAt ℝ p x) (hq : DifferentiableAt ℝ q x) :
    gradient (p+q) x = gradient p x + gradient q x := by
  apply (InnerProductSpace.toDual ℝ (E N)).injective
  rw [map_add,toDual_gradient,toDual_gradient,toDual_gradient,fderiv_add hp hq]

lemma slow_linear (hy : Reg O Y) (hz : Reg O Z) :
    EqOn (RefBuild.slow (Y+Z)) (RefBuild.slow Y + RefBuild.slow Z) O := by
  intro x hx
  ext s
  rw [slow_eq (hy.add hz) hx,Pi.add_apply,Pi.add_apply,slow_eq hy hx,slow_eq hz hx]
  exact ((hy.at_s hx s).of_le (by simp : (2:ℕ∞ω) ≤ ∞)).laplacian_add
    ((hz.at_s hx s).of_le (by simp))

lemma slow_agree (ho : IsOpen O) (hy : Reg O Y) (hz : Reg O Z) (he : EqOn Y Z O) :
    EqOn (RefBuild.slow Y) (RefBuild.slow Z) O := by
  intro x hx
  ext s
  have ht : (fun y => Y y s) =ᶠ[𝓝 x] fun y => Z y s :=
    (ho.eventually_mem hx).mono fun _ h => congrFun (he h) s
  rw [slow_eq hy hx,slow_eq hz hx]
  exact (InnerProductSpace.laplacian_congr_nhds ht).eq_of_nhds

lemma mixed_agree (ho : IsOpen O) (hr : Smooth O ρ) (hp : Smooth O p)
    (he : EqOn ρ p O) (hy : EqOn Y Z O) :
    EqOn (RefBuild.mixed ρ Y) (RefBuild.mixed p Z) O := by
  intro x hx
  ext s
  have ht : ρ =ᶠ[𝓝 x] p := (ho.eventually_mem hx).mono fun _ h => he h
  have hs : (fun y => rd Y 1 y s) =ᶠ[𝓝 x] fun y => rd Z 1 y s :=
    (ho.eventually_mem hx).mono fun _ h => congrFun (congrArg (iteratedDeriv 1) (hy h)) s
  rw [mixed_eq (hr _ hx),mixed_eq (hp _ hx),hs.gradient_eq,hs.eq_of_nhds,ht.gradient_eq,Lap,Lap,
    (InnerProductSpace.laplacian_congr_nhds ht).eq_of_nhds]

lemma mixed_linear (ho : IsOpen O) (hr : Smooth O ρ) (hy : Reg O Y) (hz : Reg O Z) :
    EqOn (RefBuild.mixed ρ (Y+Z)) (RefBuild.mixed ρ Y + RefBuild.mixed ρ Z) O := by
  intro x hx
  ext s
  let f := fun y => rd Y 1 y s
  let g := fun y => rd Z 1 y s
  have he : (fun y => rd (Y+Z) 1 y s) =ᶠ[𝓝 x] f+g := by
    filter_upwards [ho.eventually_mem hx] with y h
    simp only [rd,iteratedDeriv_one,Pi.add_apply,f,g]
    exact deriv_add ((hy.slice h).differentiable (by simp) _)
      ((hz.slice h).differentiable (by simp) _)
  have hf : DifferentiableAt ℝ f x := ((hy.line 1).at_s hx s).differentiableAt (by simp)
  have hg : DifferentiableAt ℝ g x := ((hz.line 1).at_s hx s).differentiableAt (by simp)
  rw [Pi.add_apply,Pi.add_apply,mixed_eq (hr _ hx),mixed_eq (hr _ hx) Y,mixed_eq (hr _ hx) Z,
    he.gradient_eq,he.eq_of_nhds,grad_add hf hg,inner_add_right,Pi.add_apply]
  unfold f g
  ring

end Corner.SeedSeries
