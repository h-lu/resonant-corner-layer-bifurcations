module
public import Resonant.RootMotion.Stable

@[expose] public noncomputable section
namespace Corner.RootMotion
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {N k n m j l i o : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G : ℝ → E k → E k}
    {a b c s t r A B C H ε δ η ρ p θ T : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
    {d : Data N} {f g : Field N} {U : Family N} {χ : ClusterChart N k}
open Module Reduce
open PhaseIndex (Sym index nullity)

def field (F : ℝ → E k → E k) (p : ℝ × E k) := (p.1,F p.1 p.2)

lemma partial_cont (hf : ContDiffAt ℝ ∞ (Function.uncurry F) (t,x)) :
    ContDiffAt ℝ ∞ (fun p : ℝ × E k => fderiv ℝ (F p.1) p.2) (t,x) := by
  have he : ContDiffAt ℝ ∞
      (Function.uncurry (fun p : ℝ × E k => F p.1)) ((t,x),x) :=
    hf.comp (f := fun z => (z.1.1,z.2)) ((t,x),x)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact he.fderiv (g := Prod.snd) contDiffAt_snd (by simp)

lemma vertical (hf : DifferentiableAt ℝ (Function.uncurry F) (t,x)) (y : E k) :
    fderiv ℝ (F t) x y = fderiv ℝ (Function.uncurry F) (t,x) (0,y) := by
  have h := hf.hasFDerivAt.comp (f := fun z => (t,z)) x
    ((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id x))
  exact DFunLike.congr_fun h.fderiv y

lemma invert (hf : ContDiffAt ℝ ∞ (Function.uncurry F) (t,x))
    (hi : Function.Injective (fderiv ℝ (F t) x)) :
    Function.Bijective (fderiv ℝ (field F) (t,x)) := by
  have hd := hf.differentiableAt (by simp)
  have he := (hasFDerivAt_fst (𝕜 := ℝ) (p := (t,x))).prodMk hd.hasFDerivAt
  have h : Function.Injective (fderiv ℝ (field F) (t,x)) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a,b⟩ hz
    erw [he.fderiv] at hz
    change (a,fderiv ℝ (Function.uncurry F) (t,x) (a,b)) = 0 at hz
    rw [Prod.mk_eq_zero] at hz ⊢
    refine ⟨hz.1,hi ?_⟩
    rw [map_zero]
    exact (vertical hd b).trans (by simpa only [hz.1] using hz.2)
  exact ⟨h,(LinearMap.injective_iff_surjective
    (f := (fderiv ℝ (field F) (t,x)).toLinearMap)).mp h⟩

structure Branch (F : ℝ → E k → E k) (t : ℝ) (x : E k) (γ : ℝ → E k) : Prop where
  starts : γ t = x
  cont : ContinuousAt γ t
  solves : ∀ᶠ s in 𝓝 t, F s (γ s) = 0
  unique : ∀ᶠ p in 𝓝 (t,x), F p.1 p.2 = 0 → p.2 = γ p.1

lemma branch (hf : ContDiffAt ℝ ∞ (Function.uncurry F) (t,x))
    (hi : Function.Injective (fderiv ℝ (F t) x)) (hz : F t x = 0) :
    ∃ γ, Branch F t x γ := by
  have hb := invert hf hi
  let T := ContinuousLinearEquiv.ofBijective (fderiv ℝ (field F) (t,x))
    (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)
  have h : ContDiffAt ℝ ∞ (field F) (t,x) := contDiffAt_fst.prodMk hf
  have he : HasFDerivAt (field F) (T : _ →L[ℝ] _) (t,x) :=
    (h.differentiableAt (by simp)).hasFDerivAt
  have hn : (∞:ℕ∞ω) ≠ 0 := by simp
  let V := h.localInverse he hn
  have hc : field F (t,x) = (t,0) := by simp [field,hz]
  have hs : ContDiffAt ℝ ∞ V (t,0) := hc ▸ h.to_localInverse he hn
  have hg : V (t,0) = (t,x) := by rw [← hc]; exact h.localInverse_apply_image he hn
  have ht : ContinuousAt (fun s : ℝ => (s,(0:E k))) t := continuousAt_id.prodMk continuousAt_const
  have hr : ∀ᶠ p in 𝓝 (t,0), field F (V p) = p := by
    rw [← hc]; exact (h.hasStrictFDerivAt he hn).eventually_right_inverse
  have hl : ∀ᶠ p in 𝓝 (t,x), V (field F p) = p :=
    (h.hasStrictFDerivAt he hn).eventually_left_inverse
  refine ⟨fun s => (V (s,0)).2,congrArg Prod.snd hg,hs.continuousAt.snd.comp (f := fun s => (s,(0:E k))) (x := t) ht,?_,?_⟩
  · filter_upwards [ht.eventually hr] with s hu
    change ((V (s,0)).1,F (V (s,0)).1 (V (s,0)).2) = (s,0) at hu
    rw [Prod.mk.injEq] at hu
    simpa only [hu.1] using hu.2
  filter_upwards [hl] with p hp he
  rw [field,he] at hp
  exact congrArg Prod.snd hp.symm

end Corner.RootMotion
