module
public import Resonant.GroundForm.Entries

@[expose] public noncomputable section
namespace Corner.GroundForm
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip Rayleigh Rungs
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ γ η d A D B : ℝ} {S : Scale} {i j : Axis} {l k m n N : ℕ}
  {q p : Meridian.Index} {σ : Bool} {u w y f g : graph S.A} {T U : Op S}
  {W : Submodule ℂ (graph S.A)} {P : Problem S}
open GroundBand 
variable {F G : Strip.Field} {d₁ d₂ : ℝ → ℂ} {U V : Line} {p₀ : Plane} {y₁ y₂ : Meridian.H}

def parity (i : Axis) : ℝ := if i = 1 then -1 else 1

def reflect (F : Strip.Field) (i j : Axis) (p : Plane) :=
  parity i * parity j * F (-p.1,p.2)

def evenPart (F : Strip.Field) (i j : Axis) := F + reflect F i j

lemma radial_parity (hv : Calibrated v) (H : Ground v S γ) (i : Axis) (z : ℝ) :
    radial S i (-z) = parity i * radial S i z := by
  have he : Function.Even (S.L.φ 0) := by
    rcases H.first with he|he
    · rw [he]; exact hv.even
    rw [he]
    exact fun t => congrArg Neg.neg (hv.even t)
  have hd := congrArg (fun f => deriv f z)
    (show (fun t => S.L.φ 0 (-t)) = S.L.φ 0 from funext he)
  unfold radial parity
  split
  · simpa only [deriv_comp_neg,neg_eq_iff_eq_neg,neg_one_mul] using hd
  rw [he,one_mul]

lemma reflected (hF : Slab h F) (i j : Axis) : Slab h (reflect F i j) := by
  refine ⟨contDiff_const.mul (hF.smooth.comp (f := fun p : Plane => (-p.1,p.2))
    (contDiff_fst.neg.prodMk contDiff_snd)),fun z x => ?_,fun p hp => ?_⟩
  · exact congrArg (parity i * parity j * ·) (hF.per (-z) x)
  rw [reflect,hF.off _ (by simpa [InBand] using hp),mul_zero]

lemma even_slab (hF : Slab h F) (i j : Axis) : Slab h (evenPart F i j) := by
  have hr := reflected hF i j
  exact ⟨hF.smooth.add hr.smooth,fun z => (hF.per z).add (hr.per z),
    fun p hp => by rw [evenPart,Pi.add_apply,hF.off p hp,hr.off p hp,add_zero]⟩

lemma reflected_integral (hv : Calibrated v) (H : Ground v S γ) (F : Strip.Field)
    (i j : Axis) (d e : ℝ → ℂ) (x : ℝ) :
    (∫ z, star (tensor (radial S i) d z x) *
      (asWave (reflect F i j) * tensor (radial S j) e) z x) =
    ∫ z, star (tensor (radial S i) d z x) *
      (asWave F * tensor (radial S j) e) z x := by
  refine Eq.trans ?_ (integral_neg_eq_self _ volume)
  apply integral_congr_ae
  filter_upwards with z
  simp only [tensor,Pi.mul_apply,axial,Meridian.angular,asWave,reflect,radial_parity hv H,
    Complex.star_def,map_mul,Complex.ofReal_mul,Complex.conj_ofReal]
  ring

lemma same (hv : Calibrated v) (H : Ground v S γ) (hF : Slab h F)
    (hf : f ∈ GroundBand.first S) (i j : Axis) :
    ⟪f,entry S (reflect F i j) i j f⟫_ℂ = ⟪f,entry S F i j f⟫_ℂ := by
  obtain ⟨d,hd,hr⟩ := separated hf
  have hi := tensor_slot hd hr i
  have hj := tensor_slot hd hr j
  rw [entry_pair,entry_pair,hi.scalar ((reflected hF i j).good.rep hj),hi.scalar (hF.good.rep hj)]
  simp only [bracket,cylInt,reflected_integral hv H]


lemma double (hv : Calibrated v) (H : Ground v S γ) (hF : Slab h F)
    (hf : f ∈ GroundBand.first S) (i j : Axis) :
    energy (entry S (evenPart F i j) i j) f = 2 * energy (entry S F i j) f := by
  have he (y : Meridian.H) :
      mult (evenPart F i j) y = mult F y + mult (reflect F i j) y := by
    apply Lp.ext
    filter_upwards [(even_slab hF i j).good.mult_ae y,
      Lp.coeFn_add (mult F y) (mult (reflect F i j) y),hF.good.mult_ae y,
      (reflected hF i j).good.mult_ae y] with p ha hb hc hd
    rw [ha,hb,Pi.add_apply,hc,hd,evenPart,Pi.add_apply,Complex.ofReal_add,add_mul]
  have hh := same hv H hF hf i j
  rw [entry_pair,entry_pair] at hh
  rw [energy,energy,entry_pair,entry_pair,he,inner_add_right,hh,Complex.add_re,two_mul]


end Corner.GroundForm
