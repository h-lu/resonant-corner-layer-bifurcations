module
public import Resonant.FibreShape.Pair
public import Resonant.PoleSource.Profile

@[expose] public noncomputable section
namespace Corner.FibreShape
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ShapeAngle ShapeODE ShapeTaylor
open FibreGauge (Warp)
variable {v : Normal} {P : Revolution} {K : Set ℝ} {ρ x t z : ℝ}
  {p : Plane} {F : Profile} {B : ShapeStrip.AxialBlock v P} {j n : ℕ}

def height (P : Revolution) (p : Plane) (r : ℝ) :=
  FibreMultiplier.altitude (base P p.1) r p.2

lemma radial_height (hf : TorusFamily P) : Radial P.I (height P) := by
  refine ⟨fun p hp => ?_,fun ρ hr x => ?_⟩
  · obtain ⟨_,hg,hn,_⟩ := joint_frame hf hp.1 p.2
    have h := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff (n := ∞)
    have h₁ := (h.contDiffAt.comp p hg).comp (f := Prod.fst) (p,(0:ℝ)) contDiffAt_fst
    have h₂ := (h.contDiffAt.comp p hn).comp (f := Prod.fst) (p,(0:ℝ)) contDiffAt_fst
    exact h₁.add (contDiffAt_snd.mul h₂)
  funext r
  simp only [height,FibreMultiplier.altitude,(frame hf hr).gp x,(frame hf hr).np x]

def Positive (P : Revolution) := ∀ ρ ∈ P.I, ∀ t, 0 < P.γ ρ t 1

lemma pos (h : Positive P) (hp : p ∈ Sector P.I) : 0 < height P p 0 := by
  simp only [height,FibreMultiplier.altitude,zero_mul,add_zero]
  exact h _ hp.1 _

lemma scaled (hf : TorusFamily P) (hr : Radial P.I F) :
    Radial P.I (fun p t => F p (t * radius P p.1 p.2)) := by
  refine ⟨fun p hp => ?_,fun ρ hρ x => ?_⟩
  · have ha := ((radius_smooth hf _ hp.1).2 p.2).comp (f := Prod.fst) (p,(0:ℝ)) contDiffAt_fst
    let f := fun z : Plane × ℝ => (z.1,z.2 * radius P z.1.1 z.1.2)
    have hh := hr.smooth p hp
    rw [show (p,(0:ℝ)) = f (p,0) by simp [f]] at hh
    exact hh.comp (f := f) (p,0) (contDiffAt_fst.prodMk (contDiffAt_snd.mul ha))
  simp only [hr.periodic _ hρ,(radius_smooth hf ρ hρ).1 x]

set_option linter.concreteInstances false
variable [warp : Warp]

def scaledGain (P : Revolution) (p : Plane) (r : ℝ) :=
  Warp.g (height P p (r * radius P p.1 p.2))

lemma gain_reg (hf : TorusFamily P) : Radial P.I (scaledGain P) := by
  have he := scaled hf (radial_height hf)
  exact ⟨fun p hp => Warp.smooth.contDiffAt.comp _ (he.smooth p hp),
    fun ρ hr x => congrArg (fun f => Warp.g ∘ f) (he.periodic ρ hr x)⟩

def factor (P : Revolution) := scaledGain P * PoleSource.factor P

lemma factor_reg (hf : TorusFamily P) : Radial P.I (factor P) :=
  ShapeMetric.product (gain_reg hf) (PoleSource.factor_reg hf)

lemma factor_value (G : ShapeStrip.AxialBlock v P) (ρ z x : ℝ) :
    factor P (ρ,x) z = FibreMultiplier.coeff (G.Y ρ) ((G.Y ρ).a x*z) x *
      ((G.Y ρ).b ((G.Y ρ).a x*z) x ^ 2 / (G.Y ρ).U ((G.Y ρ).a x*z) x) := by
  rw [mul_comm ((G.Y ρ).a x)]
  change _ * (_ / _) = _ * (_ / Real.sqrt (_ / (_ * _ ^ (1:ℕ))))
  rw [pow_one]
  rfl

open ShapeSlide
open PoleSource (Control)
open ShapeOrder (tests shrink)
lemma profile_bound (W : ShapeSlide.Domain P.I K) (hf : TorusFamily P) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ρ ∈ K, ∀ p, Strip.InBand h p →
      PoleSource.Control (fun q => slide (factor P) q p) (ρ,h) C := by
  have hu := factor_reg hf
  obtain ⟨A,hA,ha⟩ := uniform W hu
  obtain ⟨B,hB,hb⟩ := uniform W (variation_radial W.opened hu false)
  obtain ⟨C,hC,hc⟩ := uniform W (variation_radial W.opened hu true)
  refine ⟨A+B+C,by positivity,(ShapeOrder.freq (R := fun y =>
      PoleSource.Control (fun q => slide (factor P) q y.2) y.1 (A+B+C))).mp ?_⟩
  filter_upwards [(shrink K).eventually ha,(shrink K).eventually hb,(shrink K).eventually hc,
    tangent W hu false,tangent W hu true,ShapeOrder.inside K] with y h₁ h₂ h₃ ht ht' hi
  refine ⟨((h₁ _ hi.1 _).2.trans (by linarith)),?_⟩
  rintro (_|_)
  · exact ⟨_,ht,(h₂ _ hi.1 _).2.trans (by linarith)⟩
  exact ⟨_,ht',(h₃ _ hi.1 _).2.trans (by linarith)⟩

end Corner.FibreShape
