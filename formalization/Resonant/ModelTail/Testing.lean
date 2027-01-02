module
public import Resonant.ModelTail.Double

@[expose] public noncomputable section
namespace Corner.ModelTail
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
variable {δ : ℝ}
open GraphBounds


lemma adjoint (hd : Valid M h) (hs : S.L.potential = v.lower) (a : ℝ)
    (hf : rapidWave f) (hg : rapidWave g) :
    conj (discrepancy v M h a f g) = discrepancy v M h a g f := by
  simp only [discrepancy,map_sub,map_mul,Complex.conj_ofReal,Quartic.bracket_conj hf hg]
  congr 1
  apply mul_left_cancel₀ period_ne
  rw [cylinderForm,cylinderForm,← Complex.conj_ofReal period,← map_mul,Complex.conj_ofReal,
    hd.form hs 0 (lifted S hf) (lifted S hg),hd.form hs 0 (lifted S hg) (lifted S hf)]
  exact (inner_conj_symm (operator S M h 0 (Meridian.lift S hg)) (Meridian.lift S hf)).trans
    (hd.symm S 0 _ _)

lemma fraction (hd : Valid M h) (hc : FlatForm.Control S M h c)
    (hc' : c ≤ 1) (hf : rapidWave f) :
    ‖cell (Strip.correction S M h 1 1) 0 0 f f‖ ≤ waveNorm f ^ 2 := by
  have he (p : Plane) : |Strip.correction S M h 1 1 p| ≤ 1 := by
    refine (hc.2 1 1 p).trans ?_
    change c * 1 * 1 ≤ _
    simpa using hc'
  have hp := (hd.corrected S 1 1).good
  have ht := read (Meridian.mem hf)
  rw [cell,show part 0 f = f by rfl,ht.bracket_eq (hp.rep ht),norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos Meridian.positive,div_le_iff₀ Meridian.positive]
  exact (FlatForm.pair_bound hp he ht ht).trans_eq (by ring)

def Solves (v : Normal) (M : Cylinder) (h a : ℝ) (f y : Wave) :=
  rapidWave f ∧ rapidWave y ∧
    ∀ g : Wave, rapidWave g → discrepancy v M h a g f = bracket g y

lemma tested (hv : Calibrated v) (hd : Valid M h) (hs : S.L.potential = v.lower)
    (hc : FlatForm.Control S M h c) (hc' : c ≤ 1) (hf : Solves v M h a f u) (n : ℕ) :
    (discrepancy v M h a (up (n+1) f) (up (n+1) f)).re ≤
      waveNorm (up (n+1) f) * waveNorm (up (n+1) u) +
        2 * ((n:ℝ)+1)^2 * waveNorm (up n f)^2 := by
  have hr := up_rapid n hf.1
  have ht := up_rapid (n+1) hf.1
  have hs' := up_rapid (n+1) ht
  have he := second_discrepancy hv hd hs hf.1 n a
  rw [second,← adjoint hd hs a hs' hf.1,hf.2.2 _ hs',slide,
    Compass.diag hr] at he
  rw [show ((n:ℂ)+1)^2 = (((n:ℝ)+1)^2:ℝ) by push_cast; rfl,← Complex.ofReal_pow] at he
  have hi := congrArg Complex.re he
  simp only [Complex.sub_re,Complex.conj_re,Complex.mul_re,Complex.add_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.mul_im,mul_zero,add_zero,Complex.re_ofNat,
    Complex.im_ofNat,zero_mul,sub_zero] at hi
  have hj := (Complex.re_le_norm _).trans (Quartic.norm_bound ht (up_rapid (n+1) hf.2.1))
  have hk := (Complex.re_le_norm _).trans (fraction hd hc hc' hr)
  linarith only [hi,hj,mul_le_mul_of_nonneg_left hk (sq_nonneg ((n:ℝ)+1))]

end Corner.ModelTail
