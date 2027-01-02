module
public import Resonant.CylinderOp.Density

@[expose] public noncomputable section
namespace Corner.CylinderOp
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F G : Line} {a b C h z x t k : ℝ} {i j n m l : ℕ} {α β : ℂ}
  {f g u w : Wave} {p q : Plane} {I J : Axis}
open Words
variable {d e : Letter} {s r : List Letter} {P Q : Strip.Field}
variable {y y' : H} {c : ℝ} {T U : Words.Pairing}
open Away
variable {ι : Type} {R : Regime ι} {A D : ι → Words.Pairing}
  {B K : ι → ℝ} {Y W : ι → Wave} {χ : ι → ℂ} {E : ι → Strip.Field}
variable {H₁ H₂ : ι → Wave → ℂ}
variable {D₀ : Cylinder} {ρ σ : ℝ} {V : Matrix} {u₀ w₀ : Triple}
variable {r₀ : ℕ} {𝓜 : Fin r₀ → Cylinder} {u₀' w₀' y₀' : Packet r₀}
  {i₀ : Fin r₀} {m₀ : ℤ}
variable {F₀ G₀ : JetPull.Slot → ℂ} {φ : ℝ} {q₀ : JetPull.Slot}


def Agrees (p : Plane) (f g : Wave) := ∀ᶠ q in 𝓝 p, f q.1 q.2 = g q.1 q.2

lemma Agrees.val (he : Agrees p f g) : f p.1 p.2 = g p.1 p.2 := he.self_of_nhds

lemma Agrees.z_eq (he : Agrees p f g) : dz f p.1 p.2 = dz g p.1 p.2 := by
  have ht : Tendsto (fun z => (z,p.2)) (𝓝 p.1) (𝓝 p) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  exact Filter.EventuallyEq.deriv_eq (ht.eventually he)

lemma Agrees.x_eq (he : Agrees p f g) : dx f p.1 p.2 = dx g p.1 p.2 := by
  have ht : Tendsto (fun x => (p.1,x)) (𝓝 p.2) (𝓝 p) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact Filter.EventuallyEq.deriv_eq (ht.eventually he)

lemma Agrees.near (he : Agrees p f g) : ∀ᶠ q in 𝓝 p, Agrees q f g :=
  eventually_eventually_nhds.mpr he

lemma Agrees.flux_eq (he : Agrees p f g) (S : Scale) (M : Cylinder) (h : ℝ) (I : Axis) :
    flux S M h I f p.1 p.2 = flux S M h I g p.1 p.2 := by
  rw [read_flux,read_flux]
  simp only [triple,waveJet,he.val,he.z_eq,he.x_eq]

lemma Agrees.main_eq (he : Agrees p f g) (S : Scale) (M : Cylinder) (h : ℝ) :
    main S M h f p.1 p.2 = main S M h g p.1 p.2 := by
  have hi (I : Axis) : Agrees p (flux S M h I f) (flux S M h I g) :=
    he.near.mono fun _ hh => hh.flux_eq S M h I
  simp only [main,Pi.sub_apply,(hi 0).val,(hi 1).z_eq,(hi 2).x_eq]

def pushZ (M : Cylinder) (h : ℝ) (u w : Wave) : Wave :=
  fun z x => (h:ℂ) * stretch M h u z x -
    (h:ℂ)^2 * (z:ℂ) * ((deriv M.a x:ℝ):ℂ) * stretch M h w z x

def pushX (M : Cylinder) (h : ℝ) (w : Wave) : Wave :=
  fun z x => (h:ℂ)^2 * (M.a x:ℂ) * stretch M h w z x

lemma transported (hm : ModelSmooth M) (hd : Valid M h) (S : Scale)
    (hp : central h p) (hf : Local f (loc M h p)) (he : Agrees p g (pull M h f)) :
    (factor M h * flux S M h 1 g) p.1 p.2 = pushZ M h (radial M f) (longitudinal M f) p.1 p.2 ∧
    (factor M h * flux S M h 2 g) p.1 p.2 = pushX M h (longitudinal M f) p.1 p.2 := by
  simp only [Pi.mul_apply,he.flux_eq S M h,flux_x hm hd S hp,flux_z hm hd S hp,
    pushZ,pushX,mul_sub,normal_weight hd hp.band hf]
  have hx := tangent_weight hd hp.band hf
  refine ⟨?_,hx⟩
  rw [mul_left_comm (factor M h p.1 p.2),hx,drift]
  push_cast
  have ha : (M.a p.2:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hd.pos _).ne'
  field_simp

end Corner.CylinderOp
