module
public import Resonant.ShapeODE.Directions

@[expose] public noncomputable section
namespace Corner.ShapeODE
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {v : Normal} {M : Cylinder} {P : Revolution} {Y : ℝ → Cylinder}
  {F G U : (ℝ × ℝ) → Line} {f g : Line} {a b x h c r s u t C B ε δ ρ η : ℝ}
  {n m j i : ℕ} {K : Set ℝ} {W : ShapeJets} {p : ℝ × ℝ}
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open NormalODE ShapeAngle
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {O : Set X} {H J : X → Line} {b₀ b₁ : X → ℝ} {m₀ m₁ : ℤ}
  {V : Line}

abbrev Point := ℝ × ℝ × ℝ
def joint (F : Profile) (q : Point) := F (q.1,q.2.2) q.2.1
def shape (F : Profile) := pd F (1,0)

lemma Growing.direction (hf : Growing K m₀ F) (ho : IsOpen K) (w : Plane) :
    Growing K m₀ (pd F w) := by
  refine ⟨hf.both.dir (opened ho) w,fun ρ hr x => ?_⟩
  ext s
  let A := fun p : Plane => F p s
  have he : (fun p : Plane => A (p+(0,period))) =ᶠ[𝓝 (ρ,x)] A := by
    filter_upwards [continuousAt_fst.eventually (ho.mem_nhds hr)] with p hp
    obtain ⟨r,t⟩ := p
    simp only [A,Prod.mk_add_mk,add_zero]
    exact congrFun (hf.periodic r hp t) s
  have hh : ContDiffAt ℝ ∞ A ((ρ,x)+(0,period)) :=
    hf.both.reg.at_s (show (ρ,x)+(0,period) ∈ Sector K from ⟨by simpa, trivial⟩) s
  have hc := (hh.differentiableAt (by simp)).hasFDerivAt.comp (ρ,x)
    ((hasFDerivAt_id (ρ,x)).add_const (0,period))
  change HasFDerivAt (fun p : Plane => A (p+(0,period))) _ (ρ,x) at hc
  have hv := DFunLike.congr_fun (hc.congr_of_eventuallyEq he.symm).fderiv w
  simpa only [pd,A,Prod.mk_add_mk,add_zero,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply] using hv.symm

def includeSlot (D : Point →L[ℝ] ℝ) : ℝ →L[ℝ] Point →L[ℝ] ℝ :=
  ContinuousLinearMap.smulRightL ℝ Point ℝ D
def one := includeSlot (ContinuousLinearMap.fst ℝ ℝ Plane)
def two := includeSlot ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Plane))
def three := includeSlot ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Plane))

lemma split (hf : Growing K m₀ F) (hr : ρ ∈ K) (x s : ℝ) :
    fderiv ℝ (joint F) (ρ,s,x) = one (joint (shape F) (ρ,s,x)) +
      two (joint (rd F 1) (ρ,s,x)) + three (joint (tangent F) (ρ,s,x)) := by
  have hd : DifferentiableAt ℝ (joint F) (ρ,s,x) :=
    (hf.reorder hr x s).differentiableAt (by simp)
  have h₁ := hd.hasFDerivAt.comp (f := fun y : Plane => (y.1,s,y.2)) (ρ,x)
    ((hasFDerivAt_fst (𝕜 := ℝ)).prodMk
      ((hasFDerivAt_const s (ρ,x)).prodMk hasFDerivAt_snd))
  have h₂ := hd.hasFDerivAt.comp_hasDerivAt (f := fun t => (ρ,t,x)) s
    ((hasDerivAt_const s ρ).prodMk ((hasDerivAt_id' s).prodMk (hasDerivAt_const s x)))
  apply ContinuousLinearMap.ext
  intro q
  change _ = q.1 • pd F (1,0) (ρ,x) s + q.2.1 • iteratedDeriv 1 (F (ρ,x)) s +
    q.2.2 • pd F (0,1) (ρ,x) s
  have ha : fderiv ℝ (fun p => F p s) (ρ,x) = _ := h₁.fderiv
  have hb : deriv (F (ρ,x)) s = _ := h₂.deriv
  simp only [pd,iteratedDeriv_one,ha,hb]
  have he : q.1 • ((1,0,0):Point) + q.2.1 • ((0,1,0):Point) + q.2.2 • ((0,0,1):Point) = q :=
    by ext <;> simp
  have hu := congrArg (fderiv ℝ (joint F) (ρ,s,x)) he
  rw [map_add,map_add,map_smul,map_smul,map_smul] at hu
  exact hu.symm

end Corner.ShapeODE
