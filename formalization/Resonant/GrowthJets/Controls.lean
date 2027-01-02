module
public import Resonant.GrowthJets.Exterior

@[expose] public noncomputable section
namespace Corner.GrowthJets
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 440000
open Physical Outside Nonlinear Folds Reduce Away Locality RankOne Mobile
variable {N : ℕ} {d e : Data N} {x y z : E N} {u w f g φ ψ : Field N}
  {U V : Refs N} {S : Set (Data N)} {v : Normal} {δ : Line}
  {i j k n : ℕ} {a b c h r s t L K C ε : ℝ}
  {ι : Type} {R : Regime ι} {B B' : ι → Base N} {D T T' : ι → Set (E N)}
  {F G : ι → Family N} {Y W : ι → Field N} {α β : ι → ℝ} {I : ι → ℕ}
open Travel
variable {b₀ : Bool} {A : ι → Field N}

lemma inside (H : Joined R v S U V a δ B B' D F G r f L I α β Y W) (k : ℕ) (K : ℝ) :
    ∀ᶠ i in R.l, SpatialBound (tube B D r i) (difference B D r Y W i) k (R.h i^K) := by
  have h (k : ℕ) : Tower R false B' (gapField B B' D r f Y W) k :=
    (cut_tower H.link H.left k).sub ((mode_tower H.right k).smul (sign_poly R B D r Y W))
  have hh := interpolate H.link.right.setup.data H.link.right.mem h (gap_small H) k
  filter_upwards [hh.spatial K,H.link.subset',H.link.left.label,H.link.cut,represented H.right]
    with i hi hs hl hf hw x hx
  have he : difference B D r Y W i =ᶠ[𝓝 x] gapField B B' D r f Y W i := by
    filter_upwards [hf.one (B i).ok hl hx,(B' i).ok.isOpen.eventually_mem (hs hx)] with y hy hy'
    simp only [Travel.difference,gapField,Pi.sub_apply,Pi.mul_apply,hy,Pi.one_apply,one_mul,Pi.smul_apply,
      hw.2.1 (subset_closure hy')]
  rw [(he.iteratedFDeriv ℝ k).eq_of_nhds]
  exact hi _ (subset_closure (hs hx))

lemma controls (v : Normal) (S : Set (Data N)) (U V : Refs N) (k : ℕ) :
    Controls v S U V k := by
  intro ι R a δ B B' D F G r f L I α β Y W H K
  filter_upwards [H.left.interior,H.right.interior,H.orientation,H.link.tubes,
    exterior H.left H.link.pos H.link.fits k K,exterior H.right H.link.pos H.link.symm.fits k K,
    inside H k K] with i h₁ h₂ ho he hl hr hs
  refine ⟨h₁,h₂,ho.1,hl,?_,hs⟩
  rw [he]
  exact hr

lemma locality (H : Sheet v S U) (H' : Sheet v S V) : UniformLocalSpectrum S U V :=
  Travel.uniform H H' (controls v S U V)

end Corner.GrowthJets
