module
public import Resonant.ShapeAngle.Smooth

@[expose] public noncomputable section
namespace Corner.ShapeAngle
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {v : Normal} {M : Cylinder} {P : Revolution} {Y : ℝ → Cylinder}
  {F G : ℝ → Line} {f g : Line} {a b x h c r s u t C B ε δ ρ η : ℝ}
  {n m j i : ℕ} {K : Set ℝ} {W : ShapeJets} {p : ℝ × ℝ}
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def lift (P : Revolution) (q : ℝ × ℝ) := (q.1,angle P q.1 q.2)

lemma bijective (hf : TorusFamily P) (hr : ρ ∈ P.I) (t : ℝ) :
    Function.Bijective (fderiv ℝ (lift P) (ρ,t)) := by
  have hd := (joint hf hr t).differentiableAt (by simp)
  have he := (hasFDerivAt_fst (𝕜 := ℝ) (p := (ρ,t))).prodMk hd.hasFDerivAt
  have h : Function.Injective (fderiv ℝ (lift P) (ρ,t)) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a,b⟩ hz
    erw [he.fderiv] at hz
    change (a,fderiv ℝ (Function.uncurry (angle P)) (ρ,t) (a,b)) = 0 at hz
    rw [Prod.mk_eq_zero] at hz ⊢
    obtain ⟨rfl,hb⟩ := hz
    rw [show ((0,b):ℝ × ℝ) = b • ((0,1):ℝ × ℝ) by ext <;> simp,map_smul,
      ← vertical (joint hf hr t),(angle_deriv hf hr t).deriv,smul_eq_mul] at hb
    exact ⟨rfl,(mul_eq_zero.mp hb).resolve_right ((mul_pos (pos hf hr) (positive hf hr t)).ne')⟩
  exact ⟨h,(LinearMap.injective_iff_surjective
    (f := (fderiv ℝ (lift P) (ρ,t)).toLinearMap)).mp h⟩

lemma regular_inverse (hf : TorusFamily P) (hr : ρ ∈ P.I) (x : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry (inverse P)) (ρ,x) := by
  let t := inverse P ρ x
  have hb := bijective hf hr t
  let T := ContinuousLinearEquiv.ofBijective (fderiv ℝ (lift P) (ρ,t))
    (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)
  have h : ContDiffAt ℝ ∞ (lift P) (ρ,t) := contDiffAt_fst.prodMk (joint hf hr t)
  have he : HasFDerivAt (lift P) (T : _ →L[ℝ] _) (ρ,t) :=
    (h.differentiableAt (by simp)).hasFDerivAt
  have hn : (∞:ℕ∞ω) ≠ 0 := by simp
  let G := h.localInverse he hn
  have hc : lift P (ρ,t) = (ρ,x) := Prod.ext rfl (right hf hr x)
  have hs : ContDiffAt ℝ ∞ G (ρ,x) := hc ▸ h.to_localInverse he hn
  have hh : ∀ᶠ q in 𝓝 (ρ,x), lift P (G q) = q := by
    rw [← hc]
    exact (h.hasStrictFDerivAt he hn).eventually_right_inverse
  apply hs.snd.congr_of_eventuallyEq
  filter_upwards [hh,continuousAt_fst.eventually (hf.1.mem_nhds hr)] with q hq hp
  apply (increasing hf hp).injective
  change angle P q.1 (inverse P q.1 q.2) = angle P q.1 (G q).2
  have he : (G q).1 = q.1 := (congrArg Prod.fst hq : (lift P (G q)).1 = q.1)
  have ha : angle P (G q).1 (G q).2 = q.2 := congrArg Prod.snd hq
  rw [he] at ha
  rw [ha,right hf hp]

end Corner.ShapeAngle
