module
public import Resonant.FibreMultiplier.Trial
public import Resonant.Carrier.Three
public import Resonant.Carrier.Amplitudes
public import Resonant.Carrier.RealPart
public import Resonant.Carrier.Replacement
public import Resonant.Carrier.Source
public import Resonant.Carrier.Result

@[expose] public noncomputable section
set_option linter.concreteInstances false
variable [warp : Corner.FibreGauge.Warp]

-- Fibre-weighted version of Resonant.Carrier.Three
namespace Corner.Carrier
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Meridian
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w : Wave} {a b x y h c r t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
variable {S : Scale} {P : Strip.Bound S M h} {u : Wave} {l k : ℕ}
open Centers Quartic
variable {σ τ : Bool}
variable {p q : ℝ} {s : ℂ}
variable {e d ξ ζ : Wave} {α β γ μ : ℂ}
variable {R : ℝ} {z : ℝ}
open Asymptotics Trial FlatForm
variable {F G Y U V : Line} {a₀ a₁ a₂ a₃ : ℝ → ℂ}

structure AxialThree (M : Cylinder) (b A : ℝ) (a d : ℝ → ℂ) : Prop where
  base : Tone 0 A a
  side : Tone b A d
  center : ∀ x, ‖a x‖^2 = 4*(FibreMultiplier.leading M x)^2
  square : ∀ x, ‖d x‖^2 = (FibreMultiplier.leading M x)^2

lemma axial_main_pair (hU : Response v 0 p U) (hV : Response v 4 q V) (H : AxialThree M b A a₀ a₁)
    (hc : c = -avg (fun x => FibreMultiplier.leading M x ^ 2) * (4*p+2*q)) :
    let F := forcingLine v
    (c:ℂ) +
      (bracket (tensor F a₀) (tensor U a₀) + bracket (tensor F a₁) (tensor V a₁) +
        bracket (tensor F (star a₁)) (tensor V (star a₁))) = 0 := by
  have hz : ∀ x, ‖(star a₁) x‖^2 = (FibreMultiplier.leading M x)^2 :=
    fun x => by rw [Pi.star_apply,norm_star,H.square]
  dsimp only
  rw [hU.diag H.center,hV.diag H.square,hV.diag hz,hc]
  unfold avg
  rw [intervalIntegral.integral_const_mul]
  push_cast
  ring

theorem axial_three_pair (hv : Calibrated v) (hU : Response v 0 p U) (hV : Response v 4 q V)
    (H : AxialThree M b A a₀ a₁) (hc : c = -avg (fun x => FibreMultiplier.leading M x ^ 2) * (4*p+2*q))
    (hε : 0 ≤ ε) (hb : 1 ≤ ε*|b|) :
    ‖(c:ℂ) + bracket (rhs v a₀ a₁) (total U V a₀ a₁)‖ ≤
      (4*|q|+2*|p|)*(4*A*A)*ε := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := spacing hb
  rw [rhs,terms (source_rapid hv) hU.radial hV.radial H.base.circ H.side.circ,
    ← add_assoc,axial_main_pair hU hV H hc,zero_add]
  exact (six (hV.off H.base H.side hε h₁) (hV.off H.base H.side.star hε h₂)
    (hU.off H.side H.base hε h₃) (hU.off H.side.star H.base hε h₄)
    (hV.off H.side H.side.star hε h₅) (hV.off H.side.star H.side hε h₆)).trans_eq (by ring)
end Corner.Carrier

-- Fibre-weighted version of Resonant.Carrier.Amplitudes
namespace Corner.Carrier
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Meridian
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w : Wave} {a b x y h c r t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
variable {S : Scale} {P : Strip.Bound S M h} {u : Wave} {l k : ℕ}
open Centers Quartic
variable {σ τ : Bool}
variable {p q : ℝ} {s : ℂ}
variable {e d ξ ζ : Wave} {α β γ μ : ℂ}
variable {R : ℝ} {z : ℝ}
open Asymptotics Trial FlatForm
variable {F G Y U V : Line} {a₀ a₁ a₂ a₃ : ℝ → ℂ}

def axial_weight (M : Cylinder) (x : ℝ) := (FibreMultiplier.leading M x : ℂ)

def axial_center (M : Cylinder) (x : ℝ) := 2 * axial_weight M x

def axial_side (M : Cylinder) (n : ℕ) (U : Line) (s : ℂ) (x : ℝ) :=
  axial_weight M x * leading n U s x ^ 2

lemma axial_nzero (hm : ModelSmooth M) : Circular (axial_weight M) := by
  obtain ⟨h,hd⟩ := (Strip.valid hm).exists
  exact ⟨Complex.ofRealCLM.contDiff.comp hd.axial_nzero_smooth,hd.axial_nzero_per.comp Complex.ofReal⟩

lemma axial_family (hv : Calibrated v) (hm : ModelSmooth M) :
    ∃ C > 0, ∀ (n : ℕ) (s : ℂ) U r, ‖s‖ = 1 → Locked v M r U →
      AxialThree M (2*n) C (axial_center M) (axial_side M n U s) := by
  obtain ⟨A,hA,ha⟩ := (axial_nzero hm).tone
  obtain ⟨B,hB,hb⟩ := phase_bound hv M
  obtain ⟨D,hD,hd⟩ := ((axial_nzero hm).scale 2).tone
  let R := 4*1*(4*1*B)
  let K := 4*A*(4*R*R)
  refine ⟨max D K,hD.trans_le (le_max_left ..),fun n s U r hs hu => ?_⟩
  have ht := leading_tone n hs (hb r U hu)
  have ht' := ha.mul (ht.mul ht)
  rw [zero_add,← two_mul] at ht'
  have hk : Tone (2*n) K (axial_side M n U s) := by
    have hh : axial_side M n U s = axial_weight M * (leading n U s * leading n U s) := by
      funext x
      simp only [axial_side,Pi.mul_apply,pow_two]
    rw [hh]
    exact ht'
  refine ⟨hd.mono (le_max_left ..),hk.mono (le_max_right ..),fun x => ?_,fun x => ?_⟩
  · rw [axial_center,norm_mul,axial_weight,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
    norm_num
  · rw [axial_side,norm_mul,axial_weight,Complex.norm_real,Real.norm_eq_abs,norm_pow,leading_norm n U hs,
      one_pow,mul_one,sq_abs]

theorem axial_three_waves (hv : Calibrated v) (hU : Response v 0 p U) (hV : Response v 4 q V)
    (M : Cylinder) (A B : ℝ) :
    ∃ D, ∀ {h b a₀ a₁}, Aligned v M h 4 b B → AxialThree M b A a₀ a₁ →
      Approx v M h D (rhs v a₀ a₁) (total U V a₀ a₁) := by
  obtain ⟨D,hD⟩ := hU.approx hv M A B
  obtain ⟨E,hE⟩ := hV.approx hv M A B
  exact ⟨D+E+E,fun ha h => ((hD ha.zero h.base).add ha.pos.le
    (hE ha h.side)).add ha.pos.le (hE ha.neg h.side.star)⟩
end Corner.Carrier

-- Fibre-weighted version of Resonant.Carrier.RealPart
namespace Corner.Carrier
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Meridian
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w : Wave} {a b x y h c r t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
variable {S : Scale} {P : Strip.Bound S M h} {u : Wave} {l k : ℕ}
open Centers Quartic
variable {σ τ : Bool}
variable {p q : ℝ} {s : ℂ}
variable {e d ξ ζ : Wave} {α β γ μ : ℂ}
variable {R : ℝ} {z : ℝ}
open Asymptotics Trial FlatForm
variable {F G Y U V : Line} {a₀ a₁ a₂ a₃ : ℝ → ℂ}

def axial_squareSource (M : Cylinder) (f : Wave) : Wave := fun z x => axial_weight M x * (f z x)^2

lemma axial_match_rhs (v : Normal) (M : Cylinder) (n : ℕ) (U : Line) (hs : ‖s‖ = 1) :
    rhs v (axial_center M) (axial_side M n U s) =
      axial_squareSource M (twice (tensor v.φ (leading n U s))) := by
  funext z x
  have he : star (leading n U s x)*leading n U s x = 1 := by
    simpa only [sesq,leading_norm n U hs,one_pow,Complex.ofReal_one] using
      Strip.sesq_diag (leading n U s x)
  simp only [rhs,total,axial_squareSource,axial_center,axial_side,axial_weight,twice,tensor,forcingLine,axial,angular,
    Pi.add_apply,Pi.star_apply,Pi.mul_apply,star_mul,star_pow,Complex.star_def,Complex.conj_ofReal,
    Complex.ofReal_pow]
  rw [Complex.star_def] at he
  linear_combination -2*(FibreMultiplier.leading M x:ℂ)*(v.φ z:ℂ)^2 * he
end Corner.Carrier

-- Fibre-weighted version of Resonant.Carrier.Replacement
namespace Corner.Carrier
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Meridian
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w : Wave} {a b x y h c r t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
variable {S : Scale} {P : Strip.Bound S M h} {u : Wave} {l k : ℕ}
open Centers Quartic
variable {σ τ : Bool}
variable {p q : ℝ} {s : ℂ}
variable {e d ξ ζ : Wave} {α β γ μ : ℂ}
variable {R : ℝ} {z : ℝ}
open Asymptotics Trial FlatForm
variable {F G Y U V : Line} {a₀ a₁ a₂ a₃ : ℝ → ℂ}

def axial_mult (M : Cylinder) (h : ℝ) (f : Wave) : Wave := fun z x => (FibreMultiplier.value M h z x:ℂ)*f z x

def axial_base (M : Cylinder) (f : Wave) : Wave := fun z x => axial_weight M x*f z x

lemma axial_diff_eq (M : Cylinder) (h : ℝ) (f g : Wave) :
    axial_sourceW M h f - axial_squareSource M g =
      (axial_mult M h f - axial_base M g)*f + axial_base M (f-g)*g := by
  funext z x
  simp only [axial_mult,axial_sourceW,axial_squareSource,axial_base,axial_weight,Pi.sub_apply,Pi.mul_apply,Pi.add_apply]
  ring

lemma axial_replacement (hd : Strip.Valid M h) (hf : rapidWave f) (hg : rapidWave g)
    (hs : ∀ z x, |FibreMultiplier.value M h z x - FibreMultiplier.leading M x| ≤ η)
    (hw : ∀ x, ‖axial_weight M x‖ ≤ A) (hu : ∀ z x, ‖f z x‖ ≤ B)
    (hh : ∀ z x, ‖f z x - g z x‖ ≤ C) :
    waveNorm (axial_sourceW M h f - axial_squareSource M g) ≤
      (η*B+A*C)*waveNorm f + A*C*waveNorm g := by
  have h₁ : rapidWave (axial_mult M h f - axial_base M g) :=
    sub_rapid (hd.axial_mult_rapid hf) (hd.axial_nzero_mul hg)
  have h₂ : rapidWave (axial_base M (f-g)) := hd.axial_nzero_mul (sub_rapid hf hg)
  have ht (z x : ℝ) : ‖axial_base M (f-g) z x‖ ≤ A*C := factors (hw x) (hh z x)
  rw [axial_diff_eq]
  refine (wave_add (mul_rapid h₁ hf) (mul_rapid h₂ hg)).trans
    (add_le_add (product_norm h₁ hf ?_) (product_norm h₂ hg ht))
  intro z x
  have he : (axial_mult M h f - axial_base M g) z x =
      ((FibreMultiplier.value M h z x - FibreMultiplier.leading M x:ℝ):ℂ)*f z x + axial_base M (f-g) z x := by
    simp only [axial_mult,axial_base,axial_weight,Pi.sub_apply,Complex.ofReal_sub]
    ring
  rw [he]
  refine (norm_add_le ..).trans (add_le_add (factors ?_ (hu z x)) (ht z x))
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact hs z x
end Corner.Carrier

-- Fibre-weighted version of Resonant.Carrier.Source
namespace Corner.Carrier
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Meridian
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w : Wave} {a b x y h c r t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
variable {S : Scale} {P : Strip.Bound S M h} {u : Wave} {l k : ℕ}
open Centers Quartic
variable {σ τ : Bool}
variable {p q : ℝ} {s : ℂ}
variable {e d ξ ζ : Wave} {α β γ μ : ℂ}
variable {R : ℝ} {z : ℝ}
open Asymptotics Trial FlatForm
variable {F G Y U V : Line} {a₀ a₁ a₂ a₃ : ℝ → ℂ}

lemma axial_replacement_uniform (hv : Calibrated v) (hm : ModelSmooth M) (hC : 0 < C) :
    ∃ D > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ (n : ℕ) (U : Line) (s : ℂ) (ξ : Wave),
      Locked v M (meridianK M h n) U → ‖s‖ = 1 → rapidWave ξ → waveNorm ξ = 1 →
      WaveError (demodulate n ξ - LeadingWave v U) 0 0 (C*h) →
      waveNorm (axial_forcing M h ξ s - rhs v (axial_center M) (axial_side M n U s)) ≤ D * rate h := by
  obtain ⟨E,hE,he⟩ := Band.axial_mult_uniform hm
  obtain ⟨A,hA,hb⟩ := (axial_nzero hm).bound
  obtain ⟨B,hB,hφ⟩ := (fast (axial_rapid hv.smooth hv.tail)) 0
  let Y := waveNorm (axial v.φ)
  have hy : 0 ≤ Y := wave_nonneg _
  refine ⟨(E*(2*(C+B))+A*(2*C))*2 + A*(2*C)*(2*Y),by positivity,?_⟩
  filter_upwards [he,Strip.valid hm,Azimuth.small.eventually (ge_mem_nhds zero_lt_one)] with
    h hE' hd hh n U s ξ hl hs hf hn hi
  let f := s • ξ
  let g := tensor v.φ (leading n U s)
  have hc := leading_ok hv hl hs n
  have hg : Radial v.φ := ⟨hv.smooth,axial_rapid hv.smooth hv.tail⟩
  have hu : rapidWave f := smul_rapid hf s
  have hw : rapidWave g := tensor_ok hg hc
  have ht : waveNorm (twice f) ≤ 2 := by
    have hx := norm_twice hu
    rw [wave_smul hf,hs,hn,one_mul,mul_one] at hx
    exact hx
  have ht' : waveNorm (twice g) ≤ 2*Y := by
    have hx := tensor_bound hg hc fun x => (leading_norm n U hs x).le
    rw [one_mul] at hx
    exact (norm_twice hw).trans (mul_le_mul_of_nonneg_left hx (by norm_num))
  have hm' (z x : ℝ) : ‖twice f z x - twice g z x‖ ≤ 2*(C*h) :=
    (twice_diff f g z x).trans (mul_le_mul_of_nonneg_left (remodulate hi hs z x) (by norm_num))
  have hv' (z x : ℝ) : ‖twice f z x‖ ≤ 2*(C+B) := by
    have hm : ‖g z x‖ ≤ B := by
      have ht := hφ z x
      rw [pow_zero,one_mul] at ht
      exact (factors ht (leading_norm n U hs x).le).trans_eq (mul_one _)
    have hh' := norm_sub_le (g z x) (g z x - f z x)
    rw [sub_sub_cancel,norm_sub_rev (g z x)] at hh'
    refine (twice_point f z x).trans (mul_le_mul_of_nonneg_left (hh'.trans ?_) (by norm_num))
    linarith only [hm,show ‖f z x - g z x‖ ≤ C*h from remodulate hi hs z x,
      mul_le_of_le_one_right hC.le hh]
  rw [axial_match_rhs v M n U hs]
  have hh' := hd.hp
  have hz := rate_pos hh'
  have eps := le_rate hh'.le
  refine (axial_replacement hd (twice_rapid hu) (twice_rapid hw) hE' hb hv' hm').trans ?_
  calc
    _ ≤ (E*rate h*(2*(C+B))+A*(2*(C*rate h)))*2 + A*(2*(C*rate h))*(2*Y) := by
      have := wave_nonneg (twice f)
      have := wave_nonneg (twice g)
      gcongr
    _ = _ := by ring
end Corner.Carrier

-- Fibre-weighted version of Resonant.Carrier.Result
namespace Corner.Carrier
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Meridian
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w : Wave} {a b x y h c r t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
variable {S : Scale} {P : Strip.Bound S M h} {u : Wave} {l k : ℕ}
open Centers Quartic
variable {σ τ : Bool}
variable {p q : ℝ} {s : ℂ}
variable {e d ξ ζ : Wave} {α β γ μ : ℂ}
variable {R : ℝ} {z : ℝ}
open Asymptotics Trial FlatForm
variable {F G Y U V : Line} {a₀ a₁ a₂ a₃ : ℝ → ℂ}

theorem axial_tests (hv : Calibrated v) (hm : ModelSmooth M) (hw : Waves v M L ψ)
    (ht : Band.Tube v M) (hb : AxialBstar v M b) :
    ∃ R B C, AxialTests v M L ψ R B C b := by
  obtain ⟨S,hs⟩ := scale hv.lower
  obtain ⟨G,_,hg⟩ := ht.small hv hm hs
  obtain ⟨R,hR⟩ := ht.stable hv hm
  obtain ⟨p,q,hp,hq,hb,_⟩ := hb
  obtain ⟨U,hU⟩ := response hv le_rfl (by norm_num) hp
  obtain ⟨V,hV⟩ := response hv (by norm_num) (by norm_num) hq
  obtain ⟨A,hA,ha⟩ := axial_family hv hm
  obtain ⟨B,C,hC,hwin⟩ := window hv hm hw
  obtain ⟨D,hd⟩ := axial_three_waves hv hU hV M A B
  obtain ⟨E,hE,he⟩ := axial_replacement_uniform hv hm hC
  let K := (4*|q|+2*|p|)*(4*A*A)*spacingConstant v M
  refine ⟨R,D+E,max (9*G*D+D+E) (K+E*D),hR,?_⟩
  filter_upwards [Strip.valid hm,hg,hwin,he,Trial.small.eventually (ge_mem_nhds zero_lt_one)]
    with h hd' hG hh hE' hr n _ hn s hsn
  obtain ⟨P,hP⟩ := hh n hn
  have h₃ := ha n s P _ hsn hP.locked
  have h₄ := hd hP.aligned h₃
  have hf := axial_force_rapid hd' hP.rapid s
  have h₅ := hE' n P s _ hP.locked hsn hP.rapid hP.norm hP.small
  have hy := hd'.hp
  have hz := rate_pos hy
  have hD := spacing_pos hv hm
  have h₆ := axial_three_pair hv hU hV h₃ hb (mul_pos hD hy).le (spacing_lower hv hm hy hP.locked.lower)
  rw [← mul_assoc] at h₆
  exact ⟨_,residual_mono (h₄.residual hd' hs hG hf h₅) hy.le
    (mul_le_mul_of_nonneg_right (le_max_left ..) hz.le),
    (h₄.bound hy.le).trans (le_add_of_nonneg_right hE.le),
    h₄.source_bound hf hE.le h₅ hr,
    (h₄.pair hy.le hf h₅ h₆ (by positivity)).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) hz.le)⟩

theorem axial_one_pair (hv : Calibrated v) (hm : ModelSmooth M) (hw : Waves v M L ψ)
    (ht : Band.Tube v M) : AxialOnePair v M L ψ := by
  obtain ⟨b,hb,_⟩ := axial_bstar hv hm
  obtain ⟨_,_,_,hs⟩ := axial_tests hv hm hw ht hb
  exact hs.onePair hv hm hw hb
end Corner.Carrier
