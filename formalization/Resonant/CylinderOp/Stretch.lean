module
public import Resonant.CylinderOp.Weighted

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


def Local (f : Wave) (p : Plane) := DifferentiableAt ℝ (Function.uncurry f) p

lemma Local.z_eq (hf : Local f p) : dz f p.1 p.2 = fderiv ℝ (Function.uncurry f) p (1,0) :=
  (hf.hasFDerivAt.comp_hasDerivAt p.1 (f := fun t => (t,p.2)) (l := Function.uncurry f)
    ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv

lemma Local.x_eq (hf : Local f p) : dx f p.1 p.2 = fderiv ℝ (Function.uncurry f) p (0,1) :=
  (hf.hasFDerivAt.comp_hasDerivAt p.2 (f := fun t => (p.1,t)) (l := Function.uncurry f)
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))).deriv

lemma Local.linear (hf : Local f p) (z x : ℝ) :
    fderiv ℝ (Function.uncurry f) p (z,x) = (z:ℂ)*dz f p.1 p.2 + (x:ℂ)*dx f p.1 p.2 := by
  rw [hf.z_eq,hf.x_eq,show (z,x) = z • ((1,0):Plane) + x • ((0,1):Plane) by simp,
    map_add,map_smul,map_smul,Complex.real_smul,Complex.real_smul]

def stretch (M : Cylinder) (h : ℝ) (f : Wave) : Wave :=
  fun z x => f (h * M.a x * z) x

lemma stretch_z (hf : Local f (loc M h p)) :
    HasDerivAt (fun z => stretch M h f z p.2)
      (((h*M.a p.2:ℝ):ℂ) * stretch M h (dz f) p.1 p.2) p.1 := by
  have he := hf.hasFDerivAt.comp_hasDerivAt p.1
    (((hasDerivAt_id' p.1).const_mul (h*M.a p.2)).prodMk (hasDerivAt_const p.1 p.2))
  rw [mul_one,hf.linear,Complex.ofReal_zero,zero_mul,add_zero] at he
  exact he

lemma stretch_x (hd : Valid M h) (hf : Local f (loc M h p)) :
    HasDerivAt (stretch M h f p.1)
      (((h*deriv M.a p.2*p.1:ℝ):ℂ) * stretch M h (dz f) p.1 p.2 +
       stretch M h (dx f) p.1 p.2) p.2 := by
  have ht := (hd.sm.differentiable (by simp) p.2).hasDerivAt
  have he := hf.hasFDerivAt.comp_hasDerivAt p.2 (f := fun x => (h*M.a x*p.1,x))
    (((ht.const_mul h).mul_const p.1).prodMk (hasDerivAt_id' p.2))
  rw [hf.linear,Complex.ofReal_one,one_mul] at he
  exact he

def pull (M : Cylinder) (h : ℝ) (f : Wave) := factor M h * stretch M h f

lemma normal_pull (hd : Valid M h) (hp : InBand h p) (hf : Local f (loc M h p)) :
    normalD M h (pull M h f) p.1 p.2 =
      factor M h p.1 p.2 * ((h*M.a p.2:ℝ):ℂ) * stretch M h (dz f) p.1 p.2 := by
  have hz : dz (pull M h f) p.1 p.2 = _ :=
    ((factor_z hd hp).mul (stretch_z hf)).deriv
  rw [normalD,hz,hd.logZ hp,pull,Pi.mul_apply,Pi.mul_apply]
  ring

lemma tangent_pull (hd : Valid M h) (hp : InBand h p) (hf : Local f (loc M h p)) :
    tangentD M h (pull M h f) p.1 p.2 =
      factor M h p.1 p.2 * stretch M h (dx f) p.1 p.2 := by
  have hz : dz (pull M h f) p.1 p.2 = _ :=
    ((factor_z hd hp).mul (stretch_z hf)).deriv
  have hx : dx (pull M h f) p.1 p.2 = _ :=
    ((factor_x hd hp).mul (stretch_x hd hf)).deriv
  have he : h * deriv M.a p.2 * p.1 = drift M p * (h * M.a p.2) := by
    have ha := hd.pos p.2
    rw [drift]
    field_simp
  rw [tangentD,hd.logX hp,rateX,fixedR,hx,hz,he,pull,Pi.mul_apply,Pi.mul_apply,← show
    drift M p = p.1*deriv M.a p.2 / M.a p.2 from rfl,Complex.ofReal_sub,
    Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_mul]
  ring

end Corner.CylinderOp
