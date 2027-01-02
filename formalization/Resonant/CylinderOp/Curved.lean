module
public import Resonant.CylinderOp.Angular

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


def central (h : ℝ) (p : Plane) := |p.1| < Rlog h

lemma central.band (hp : central h p) : InBand h p := by
  unfold central at hp
  unfold InBand
  linarith [abs_nonneg p.1]

lemma central.near (hp : central h p) : ∀ᶠ q in 𝓝 p, central h q :=
  continuousAt_fst.abs.eventually (gt_mem_nhds hp)

lemma matrix_eq (hm : ModelSmooth M) (S : Scale) (hp : central h p) :
    matrix S M h p = curved M h p := by
  have hh := (abs_nonneg _).trans_lt hp
  have he : switch M h p.1 = 1 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hg,_⟩ := hm
    apply (hg _).2.2
    rw [abs_div,abs_of_pos hh,div_le_iff₀ hh,one_mul]
    exact hp.le
  funext i j
  simp only [matrix,Pi.add_apply,Strip.delta,Strip.correction,mask,he,one_mul]
  ring

lemma row_add (V W : Matrix) (i : Axis) (u : Triple) :
    row (V + W) i u = row V i u + row W i u := by
  simp only [row,Pi.add_apply,Complex.ofReal_add,add_mul,Finset.sum_add_distrib]

lemma row_outer (a : ℝ) (r : Row) (i : Axis) (u : Triple) :
    row (Strip.outer a r) i u = (r i:ℂ) * ((a:ℂ) * Strip.pair r u) := by
  simp only [Strip.pair,row,Strip.outer,Complex.ofReal_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

def normalFlux (M : Cylinder) (h : ℝ) (f : Wave) (p : Plane) :=
  (fZ M h p:ℂ) * normalD M h f p.1 p.2
def tangentFlux (M : Cylinder) (h : ℝ) (f : Wave) (p : Plane) :=
  (fX M h p:ℂ) * tangentD M h f p.1 p.2

lemma flux_eq (hm : ModelSmooth M) (hd : Valid M h) (S : Scale) (hp : central h p)
    (f : Wave) (I : Axis) :
    flux S M h I f p.1 p.2 = (dZ M h p I:ℂ) * normalFlux M h f p +
      (dX M h p I:ℂ) * tangentFlux M h f p + (val I:ℂ)*((fV M h p:ℂ)*f p.1 p.2) := by
  rw [read_flux,matrix_eq hm S hp,curved,row_add,row_add,row_outer,row_outer,row_outer,
    hd.normal_eq hp.band,hd.tangent_eq hp.band,pair_val]
  rfl

lemma flux_x (hm : ModelSmooth M) (hd : Valid M h) (S : Scale) (hp : central h p) (f : Wave) :
    flux S M h 2 f p.1 p.2 = tangentFlux M h f p := by
  rw [flux_eq hm hd S hp]
  simp [dZ,dX,val]

lemma flux_z (hm : ModelSmooth M) (hd : Valid M h) (S : Scale) (hp : central h p) (f : Wave) :
    flux S M h 1 f p.1 p.2 = normalFlux M h f p - (drift M p:ℂ) * tangentFlux M h f p := by
  rw [flux_eq hm hd S hp]
  simp [dZ,dX,val,sub_eq_add_neg]

lemma flux_val (hm : ModelSmooth M) (hd : Valid M h) (S : Scale) (hp : central h p) (f : Wave) :
    flux S M h 0 f p.1 p.2 = (fV M h p:ℂ)*f p.1 p.2 -
      (rateZ M h p:ℂ) * flux S M h 1 f p.1 p.2 -
      (fderiv ℝ (logVal M h) p (0,1):ℂ) * flux S M h 2 f p.1 p.2 := by
  rw [flux_z hm hd S hp,flux_x hm hd S hp,flux_eq hm hd S hp]
  simp [dZ,dX,val,rateX]
  ring

end Corner.CylinderOp
