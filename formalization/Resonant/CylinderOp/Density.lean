module
public import Resonant.CylinderOp.Stretch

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


def speed (M : Cylinder) (r x : ℝ) := M.a x * M.c r x / M.ρ
def jac (M : Cylinder) (r x : ℝ) := speed M r x * (if M.toroidal then M.b r x else 1)
def transverse (M : Cylinder) (r x : ℝ) := jac M r x / (speed M r x)^2

def radial (M : Cylinder) (f : Wave) : Wave :=
  fun r x => (jac M r x:ℂ) * dz f r x
def longitudinal (M : Cylinder) (f : Wave) : Wave :=
  fun r x => (transverse M r x:ℂ) * dx f r x

lemma speed_pos (hm : Strip.Frame M) (hc : 0 < M.c z x) : 0 < speed M z x :=
  div_pos (mul_pos (hm.pos _) hc) hm.rho

lemma jac_pos (hm : Strip.Frame M) (hc : 0 < M.c z x) (hb : 0 < M.b z x) :
    0 < jac M z x :=
  mul_pos (speed_pos hm hc) (by split <;> positivity)

lemma weight_eq (hm : Strip.Frame M) (hc : 0 < M.c z x) (hb : 0 < M.b z x) :
    M.U z x ^ 2 * M.b z x ^ 2 = M.a x * jac M z x := by
  have ha := hm.pos x
  have hr := hm.rho
  rw [Cylinder.U,Real.sq_sqrt (by positivity),jac,speed]
  split <;> field_simp

lemma val_sq (hd : Valid M h) (hp : InBand h p) :
    factor M h p.1 p.2 ^ 2 * (valB M h p:ℂ)^2 =
      (M.a p.2:ℂ) * (jac M (radius M h p) p.2 : ℂ) := by
  change (M.U (radius M h p) p.2:ℂ)^2 * (M.b (radius M h p) p.2:ℂ)^2 = _
  exact_mod_cast weight_eq hd.toFrame (z := radius M h p) (x := p.2)
    (hd.cpos _ hp) (hd.bpos _ hp)

lemma normal_weight (hd : Valid M h) (hp : InBand h p) (hf : Local f (loc M h p)) :
    factor M h p.1 p.2 * normalFlux M h (pull M h f) p =
      (h:ℂ) * stretch M h (radial M f) p.1 p.2 := by
  have ha : (M.a p.2:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hd.pos _).ne'
  have he := val_sq hd hp
  rw [normalFlux,normal_pull hd hp hf,fZ,Complex.ofReal_pow,Complex.ofReal_div,Complex.ofReal_mul]
  change _ = (h:ℂ) * ((jac M (radius M h p) p.2:ℂ) * stretch M h (dz f) p.1 p.2)
  field_simp
  linear_combination (h:ℂ) * (stretch M h (dz f) p.1 p.2) * he

lemma tangent_weight (hd : Valid M h) (hp : InBand h p) (hf : Local f (loc M h p)) :
    factor M h p.1 p.2 * tangentFlux M h (pull M h f) p =
      (h:ℂ)^2 * (M.a p.2:ℂ) * stretch M h (longitudinal M f) p.1 p.2 := by
  have he := val_sq hd hp
  have hh : (fX M h p:ℂ) =
      (h:ℂ)^2 * (valB M h p:ℂ)^2 / (speed M (radius M h p) p.2:ℂ)^2 := by
    rw [fX,speed,← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_pow,
      ← Complex.ofReal_mul,← Complex.ofReal_div]
    apply congrArg Complex.ofReal
    change _ = _ / (M.a p.2 * valC M h p / M.ρ)^2
    rw [div_pow,div_pow,mul_pow,mul_pow,div_div_eq_mul_div]
    ring
  rw [tangentFlux,tangent_pull hd hp hf,hh]
  change _ = _ * ((transverse M (radius M h p) p.2:ℂ) * stretch M h (dx f) p.1 p.2)
  rw [transverse,Complex.ofReal_div,Complex.ofReal_pow]
  linear_combination ((h:ℂ)^2 * stretch M h (dx f) p.1 p.2 /
    (speed M (radius M h p) p.2:ℂ)^2) * he

end Corner.CylinderOp
