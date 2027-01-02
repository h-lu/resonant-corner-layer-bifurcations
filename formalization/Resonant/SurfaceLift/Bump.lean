module
public import Resonant.Surface.Infinite
public import Resonant.SliceForm.Compare

@[expose] public noncomputable section
namespace Corner.SurfaceLift
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
open Physical Outside
open SliceForm (tang tang_inner symmetry perp)
open Virial (divergence)
open Compression (window short)
variable {N n : ℕ} {d : Data N} {x y z e w : E N} {D : Set (E N)} {T : Collar d}
  {f g u p q V : Field N} {X Y : E N → E N} {χ η : Line} {v : Normal} {W : Coeff N}
  {r s t a b c h C K ε δ : ℝ} {i j m : ℕ}
open Surface (C2 Sheet grad energy Rep)
open Compression (lift lift_at lift_out inside lift_near)
variable {B : Sheet N} {A L M : ℝ} {ξ ζ : B.space} {v₁ v₂ : Space B.hd}

def bump (T : Collar d) (D : Set (E N)) (χ : Line) (f : Field N) :=
  Compression.lift T D (fun _ => χ) f

lemma smooth (hd : Geometry d) (hD : Label d D) (T : Collar d)
    (hc : Cut χ d.r₀) (hf : C2 D f) : ContDiff ℝ 2 (bump T D χ f) :=
  Compression.lift_reg hd T hD hc (fun _ _ _ h => h)
    (fun _ _ _ _ => ((hc.2.1.comp contDiff_snd).of_le (by simp)).contDiffAt) hf

lemma atR (hD : Label d D) (T : Collar d) (hy : y ∈ D) (ht : t ∈ window d) (χ : Line) (f : Field N) :
    bump T D χ f (d.atR y t) = χ t * f y := lift_at T hD hy ht

lemma out (hd : Geometry d) (hD : Label d D) (T : Collar d)
    (hx : x ∉ d.tube D (window d)) (χ : Line) (f : Field N) :
    bump T D χ f =ᶠ[𝓝 x] 0 := by
  have hk := Tube.compact_image hd (Locality.label_compact hd hD) hD.1
    (show IsCompact (window d) from isCompact_Icc)
  filter_upwards [hk.isClosed.isOpen_compl.eventually_mem hx] with z hz
  exact lift_out T hz

lemma bump_sub (T : Collar d) (D : Set (E N)) (χ : Line) (f g : Field N) :
    bump T D χ (f-g) = bump T D χ f - bump T D χ g := by
  funext x
  by_cases hx : x ∈ d.tube D (window d)
  · simp [bump,Compression.lift,hx,mul_sub]
  simp [bump,Compression.lift,hx]

lemma near (hd : Geometry d) (hD : Label d D) (T : Collar d) (hc : Cut χ d.r₀)
    (hy : y ∈ D) (ht : t ∈ window d) (f : Field N) :
    bump T D χ f =ᶠ[𝓝 (d.atR y t)] (χ ∘ T.ρ) * (f ∘ T.π) := by
  by_cases h : t ∈ tsupport χ
  · exact lift_near hd T hD hy (abs_lt.mpr (hc.2.2.2 h))
  have hn : d.atR y t ∉ tsupport (bump T D χ f) := by
    intro hx
    have he := Compression.support (f := f) (k := fun _ => χ) hd T hD hc (fun _ _ _ h => h) hx
    obtain ⟨z,hz,s,hs,he⟩ := he
    have hh := (T.inverse _ (hD.1 hy) t (short T ht)).1
    rw [he,(T.inverse _ (hD.1 hz) _ ((abs_lt.mpr (hc.2.2.2 hs)).trans T.radius)).1] at hh
    exact h (hh ▸ hs)
  have hh := (T.local_info _ (RefBuild.atR_mem hd (hD.1 hy) (short T ht))).2.1.continuousAt
  have he := hh.eventually ((isClosed_tsupport χ).isOpen_compl.eventually_mem
    (by rwa [(T.inverse _ (hD.1 hy) t (short T ht)).1] : T.ρ (d.atR y t) ∈ (tsupport χ)ᶜ))
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn,he] with z hz he'
  rw [hz,Pi.mul_apply,Function.comp_apply,image_eq_zero_of_notMem_tsupport he',zero_mul]
  rfl

end Corner.SurfaceLift
