module
public import Resonant.Strip.Identity

@[expose] public noncomputable section
namespace Corner.Strip
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g w u : Wave} {U V W : WaveJet} {M : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {i j k m n : ℕ} {p q : ℝ × ℝ}
open Meridian
variable {S : Scale}
variable {F G : Field}
variable {u₀ u₁ : Triple} {i₀ j₀ : Axis} {r : Row} {P Q : Matrix}
variable {y y₁ : H} {u₂ v₂ : graph S.A} {D D' : graph S.A →L[ℂ] H}


open scoped ENNReal

abbrev LInf := Lp ℂ ∞ meridianMeasure
def coeffFn (F : Field) (p : Plane) : ℂ := F p
def Good (F : Field) := MemLp (coeffFn F) ∞ meridianMeasure

def bounded (F : Field) : LInf :=
  if h : Good F then MemLp.toLp (coeffFn F) h else 0

def multiply : LInf →L[ℂ] H →L[ℂ] H :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL meridianMeasure ∞ 2 2

def mult (F : Field) := multiply (bounded F)

lemma Good.read (hF : Good F) : ⇑(bounded F) =ᵐ[meridianMeasure] coeffFn F := by
  rw [bounded,dite_eq_left hF]
  exact MemLp.coeFn_toLp _

lemma good_of_bound (hc : Continuous F) (hb : ∀ p, |F p| ≤ c) : Good F := by
  apply memLp_top_of_bound (Complex.continuous_ofReal.comp hc).aestronglyMeasurable c
  exact Eventually.of_forall fun p => by simpa [coeffFn] using hb p

lemma Slab.good (hF : Slab h F) : Good F := by
  obtain ⟨C,_,hb⟩ := hF.bound
  exact good_of_bound hF.smooth.continuous hb

lemma Good.mult_ae (hF : Good F) (y : H) :
    ⇑(mult F y) =ᵐ[meridianMeasure] fun p => (F p:ℂ) * y p := by
  rw [mult,multiply,ContinuousLinearMap.holderL_apply_apply]
  refine EventuallyEq.trans ((ContinuousLinearMap.mul ℂ ℂ).coeFn_holder _ _) ?_
  filter_upwards [hF.read] with p hp
  simp [hp,coeffFn]

lemma Good.rep (hF : Good F) (hf : Rep y f) : Rep (mult F y) (asWave F * f) := by
  filter_upwards [hF.mult_ae y,hf] with p hp hq
  rw [hp,hq]
  rfl

lemma Good.symm (hF : Good F) (y w : H) : ⟪mult F y,w⟫_ℂ = ⟪y,mult F w⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hF.mult_ae y,hF.mult_ae w] with p hp hq
  rw [hp,hq,RCLike.inner_apply',RCLike.inner_apply']
  change star ((F p:ℂ) * _) * _ = star _ * _
  simp only [star_mul,Complex.star_def,Complex.conj_ofReal,mul_assoc]


end Corner.Strip
