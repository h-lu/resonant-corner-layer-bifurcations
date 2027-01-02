module
public import Resonant.FibreModel.Limit
public import Resonant.ModeSign.Signs
public import Resonant.ModeSign.Sector
public import Resonant.ModePolar.Products
public import Resonant.ModePolar.Quartic
public import Resonant.ModeSign.Reduce

@[expose] public noncomputable section
set_option linter.concreteInstances false
variable [warp : Corner.FibreGauge.Warp]

-- Fibre-weighted version of Resonant.ModeSign.Signs
namespace Corner.ModeSign
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ModeTrial (axial_density Moments axial_limitB axial_limitC)
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling} {S : Meridian.Scale}
  {a b c r s h t x y z d l ε u w : ℝ} {J₀ : Line}

structure AxialLaw (v : Normal) (M : Cylinder) (J₀ : Line) : Prop where
  cal : Calibrated v
  smooth : ModelSmooth M
  moments : Moments v J₀
  star : AxialBstar v M (axial_limitB M J₀)

lemma axial_law (hv : Calibrated v) (hm : ModelSmooth M) : ∃ J₀, AxialLaw v M J₀ := by
  obtain ⟨_,J₀,hJ,_⟩ := cubicSign v hv
  obtain ⟨b,hb,_⟩ := Quartic.axial_bstar hv hm
  obtain ⟨p,q,hp,hq,rfl,hb⟩ := hb
  have h₀ := hJ 0 le_rfl (by norm_num)
  have h₄ := hJ 4 (by norm_num) (by norm_num)
  rw [Quartic.moment_unique hv le_rfl (by norm_num) hp h₀,
    Quartic.moment_unique hv (by norm_num) (by norm_num) hq h₄] at hb
  exact ⟨J₀,hv,hm,hJ,_,_,h₀,h₄,rfl,hb⟩

lemma AxialLaw.pos (H : AxialLaw v M J₀) : 0 < axial_limitB M J₀ := by
  obtain ⟨_,_,_,_,_,hp⟩ := H.star
  exact hp

lemma AxialLaw.axial_density (H : AxialLaw v M J₀) : 0 < ModeTrial.axial_density M := Quartic.axial_average_positive H.smooth

lemma AxialLaw.four (H : AxialLaw v M J₀) : 0 < J₀ 4 := by
  have hp := H.pos
  rw [axial_limitB,neg_mul,neg_pos] at hp
  have ht := neg_of_mul_neg_right hp H.axial_density.le
  linarith only [ht,at_four H.cal H.moments]

lemma AxialLaw.outer (H : AxialLaw v M J₀) (hs : s ∈ Icc (0:ℝ) 1) (ht : s < 1/4 ∨ 3/4 < s) :
    3 * axial_limitB M J₀ ≤ axial_limitB M J₀ + axial_limitC M J₀ s := by
  have he := mul_le_mul_of_nonneg_left (outer_sum H.cal H.moments hs ht) H.axial_density.le
  unfold axial_limitB axial_limitC
  linarith only [he]

lemma AxialLaw.inner (H : AxialLaw v M J₀) (hs : 1/4 < s) (ht : s < 3/4) :
    axial_limitB M J₀ + axial_limitC M J₀ s < 0 := by
  have he := mul_nonneg H.axial_density.le (inner_sum H.cal H.moments hs ht)
  unfold axial_limitB axial_limitC
  linarith only [he,mul_pos H.axial_density H.four]

lemma AxialLaw.nonzero (H : AxialLaw v M J₀) (hs : s ∈ Icc (0:ℝ) 1)
    (h₁ : s ≠ 1/4) (h₂ : s ≠ 3/4) :
    axial_limitB M J₀ + axial_limitC M J₀ s ≠ 0 ∧ axial_limitB M J₀ - axial_limitC M J₀ s ≠ 0 := by
  rcases lt_or_gt_of_ne h₁ with h|h
  · have he := H.outer hs (.inl h)
    constructor <;> linarith only [he,H.pos]
  rcases lt_or_gt_of_ne h₂ with h'|h'
  · have he := H.inner h h'
    constructor <;> linarith only [he,H.pos]
  have he := H.outer hs (.inr h')
  constructor <;> linarith only [he,H.pos]
end Corner.ModeSign

-- Fibre-weighted version of Resonant.ModeSign.Sector
namespace Corner.ModeSign
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ModeTrial (density Moments axial_limitB axial_limitC)
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling} {S : Meridian.Scale}
  {a b c r s h t x y z d l ε u w : ℝ} {J₀ : Line}
open ModeGap (Setting Track)
open ModeProduct (axial_coeffB axial_coeffC)
open Away (Regime)
variable {ι : Type} {R : Regime ι} {N P : ι → ℕ} {K : Set ℝ}
  {X Y Z : ι → ℝ}

lemma axial_signs (H : AxialLaw v M J₀) (hs : s ∈ Icc (0:ℝ) 1)
    (h₁ : s ≠ 1/4) (h₂ : s ≠ 3/4)
    (hx : Tendsto X R.l (𝓝 s)) (hy : Tendsto Y R.l (𝓝 (axial_limitB M J₀)))
    (hz : Tendsto Z R.l (𝓝 (axial_limitC M J₀ s))) :
    ∀ᶠ i in R.l, SectorSign (X i) (Y i) (Z i) := by
  by_cases h : s < 1/4 ∨ 3/4 < s
  · have h₃ := (show 0 < 3 * axial_limitB M J₀ by have := H.pos; positivity).trans_le (H.outer hs h)
    have hu : ∀ᶠ i in R.l, X i < 1/4 ∨ 3/4 < X i := by
      rcases h with h|h
      · exact (hx.eventually (gt_mem_nhds h)).mono fun _ hh => Or.inl hh
      exact (hx.eventually (lt_mem_nhds h)).mono fun _ hh => Or.inr hh
    filter_upwards [hu,(hy.add hz).eventually (lt_mem_nhds h₃)] with i hi hj
    refine ⟨fun _ => hj,fun ho hp => ?_⟩
    rcases hi with hi|hi <;> linarith
  push Not at h
  have ht := H.inner (lt_of_le_of_ne h.1 h₁.symm) (lt_of_le_of_ne h.2 h₂)
  filter_upwards [hx.eventually (lt_mem_nhds (lt_of_le_of_ne h.1 h₁.symm)),
    hx.eventually (gt_mem_nhds (lt_of_le_of_ne h.2 h₂)),
    (hy.add hz).eventually (gt_mem_nhds ht)] with i hi hj hk
  refine ⟨?_,fun _ _ => hk⟩
  rintro (ho|ho)
  · exact False.elim ((not_lt_of_ge hi.le) ho)
  · exact False.elim ((not_lt_of_ge hj.le) ho)

lemma axial_sector (D : Setting v S M L ψ) :
    ∀ K : Set ℝ, IsCompact K → K ⊆ Ioo 0 1 \ {1/4,3/4} →
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n m, CenterAt L h n m →
        let s := (meridianK M h n)^2/v.a
        s ∈ K → SectorSign s (axial_coeffB v M ψ h n m) (axial_coeffC v M ψ h n m) := by
  intro K hk hK
  obtain ⟨J₀,H⟩ := axial_law D.cal D.smooth
  apply ModeGap.all_centers D
  intro R _ N P s h hs
  have hx := hs.ratio D.cal.a_pos
  by_cases ht : s ∈ K
  · have h₁ : s ≠ 1/4 := fun he => (hK ht).2 (Or.inl he)
    have h₂ : s ≠ 3/4 := fun he => (hK ht).2 (Or.inr he)
    exact (axial_signs H hs.interval h₁ h₂ hx (ModeTrial.axial_self_limit D h hs H.star)
      (ModeTrial.axial_joint_limit D h hs h₁ h₂ H.moments)).mono fun _ hi _ => hi
  exact (hx.eventually (hk.isClosed.isOpen_compl.mem_nhds ht)).mono fun _ hi hq =>
    False.elim (hi hq)
end Corner.ModeSign

-- Fibre-weighted version of Resonant.ModePolar.Products
namespace Corner.ModePolar
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Rungs (symbol weight_nn weight_sum mass_sum)
open Rayleigh (energy)
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b c r s h C t D A B ε γ δ η ρ : ℝ} {i j n m k l : ℕ} {σ τ : Bool}
  {u w y x : graph S.A} {p q : Meridian.Index} {I K I₁ I₂ : Set Meridian.Index}
  {f g e : Wave} {α β : ℂ} {z : ℤ} {T : Op S}
open ModeCut
open ModePrimitive (shift Far Apart loss loss_nn)
open SlowEnergy (Thin price price_nn angle)
open SlowSup (Angular Controlled Estimates)
open CubicDecay (Bounded Slow)
open Away (Regime Cost Rate)
variable {f₁ g₁ f₂ g₂ : Wave} {ι : Type} {R : Regime ι} {U V W : ι → Wave}
  {N P : ι → ℕ} {Z₀ Z₁ : ι → ℤ} {X₁ X₂ X₃ : ι → ℝ} {d d₁ d₂ : ℤ}
  {Y Y₁ Y₂ : ι → graph S.A} {I₀ K₀ : ι → Set Meridian.Index}
open ModeSource (spin)
open SlowSup renaming Bound → Budget
open SlowEnergy renaming root → tenth
variable {A₀ A₁ : ι → ℂ} {F₀ F₁ : ι → graph S.A → ℂ}
open ModeRate
open Quartic (Gap)
variable {G : ι → Wave}
open ModeLocal
open ModeRate renaming Flat → Negligible
open ModeShell
variable {m₀ : ι → ℕ} {κ μ ξ : ℝ}
open ModeGap
open ModeSource (spin_zero spin_mul spin_star spin_rapid spin_norm spin_cast)
open SlowSource (rhs partner)
open SlowDemod (envelope)
open Carrier (forcingLine)
open ModeProduct (solve moment joint coeffB coeffC)
open Quartic (bracket_add bracket_mul bracket_conj inverse_symm)
variable {f₃ g₃ : Wave} {α₁ α₂ α₃ : ℂ} {p₁ p₂ p₃ : ℝ}

lemma axial_realK (M : Cylinder) (h : ℝ) (f : Wave) :
    star (axial_sourceK M h f) = axial_sourceK M h f := by
  funext z x
  simp only [axial_sourceK,Pi.star_apply,star_mul,Complex.star_def,Complex.conj_ofReal,
    starRingEnd_self_apply]
  ring

lemma axial_squareK (M : Cylinder) (h : ℝ) (f : Wave) (α β : ℂ) :
    axial_sourceK M h (twoWave f α β) = three (axial_sourceK M h f) (axial_sourceW M h f)
      (sumSq α β) (α*β) (conj (α*β)) := by
  funext z x
  simp only [axial_sourceK,twoWave,three,axial_sourceW,Pi.smul_apply,Pi.add_apply,Pi.star_apply,smul_eq_mul,
    sumSq_eq,Complex.star_def,map_add,map_mul,map_pow,Complex.conj_ofReal,starRingEnd_self_apply]
  ring

lemma axial_squareW (M : Cylinder) (h : ℝ) (f : Wave) (α β : ℂ) :
    axial_sourceW M h (twoWave f α β) = three (axial_sourceK M h f) (axial_sourceW M h f)
      (2*α*conj β) (α^2) ((conj β)^2) := by
  funext z x
  simp only [axial_sourceK,twoWave,three,axial_sourceW,Pi.smul_apply,Pi.add_apply,Pi.star_apply,smul_eq_mul,
    Complex.star_def,map_mul,map_pow,Complex.conj_ofReal]
  ring
end Corner.ModePolar

-- Fibre-weighted version of Resonant.ModePolar.Quartic
namespace Corner.ModePolar
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Rungs (symbol weight_nn weight_sum mass_sum)
open Rayleigh (energy)
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b c r s h C t D A B ε γ δ η ρ : ℝ} {i j n m k l : ℕ} {σ τ : Bool}
  {u w y x : graph S.A} {p q : Meridian.Index} {I K I₁ I₂ : Set Meridian.Index}
  {f g e : Wave} {α β : ℂ} {z : ℤ} {T : Op S}
open ModeCut
open ModePrimitive (shift Far Apart loss loss_nn)
open SlowEnergy (Thin price price_nn angle)
open SlowSup (Angular Controlled Estimates)
open CubicDecay (Bounded Slow)
open Away (Regime Cost Rate)
variable {f₁ g₁ f₂ g₂ : Wave} {ι : Type} {R : Regime ι} {U V W : ι → Wave}
  {N P : ι → ℕ} {Z₀ Z₁ : ι → ℤ} {X₁ X₂ X₃ : ι → ℝ} {d d₁ d₂ : ℤ}
  {Y Y₁ Y₂ : ι → graph S.A} {I₀ K₀ : ι → Set Meridian.Index}
open ModeSource (spin)
open SlowSup renaming Bound → Budget
open SlowEnergy renaming root → tenth
variable {A₀ A₁ : ι → ℂ} {F₀ F₁ : ι → graph S.A → ℂ}
open ModeRate
open Quartic (Gap)
variable {G : ι → Wave}
open ModeLocal
open ModeRate renaming Flat → Negligible
open ModeShell
variable {m₀ : ι → ℕ} {κ μ ξ : ℝ}
open ModeGap
open ModeSource (spin_zero spin_mul spin_star spin_rapid spin_norm spin_cast)
open SlowSource (rhs partner)
open SlowDemod (envelope)
open Carrier (forcingLine)
open ModeProduct (solve moment axial_joint axial_coeffB axial_coeffC)
open Quartic (bracket_add bracket_mul bracket_conj inverse_symm)
variable {f₃ g₃ : Wave} {α₁ α₂ α₃ : ℂ} {p₁ p₂ p₃ : ℝ}

lemma axial_expansion (D : Quartic.Allowed v M h m) (hf : rapidWave f)
    (h₁ : ModeProduct.Mixed v M h 0 (axial_sourceK M h f) (axial_sourceW M h f) δ)
    (h₂ : ModeProduct.Mixed v M h (2*m) (axial_sourceK M h f) (axial_sourceW M h f) δ)
    (α β : ℂ) :
    ∃ Q, AxialRealQuartic v M h m (twoWave f α β) Q ∧
      |Q - quartic (ModeProduct.axial_self v M h m f) (axial_joint v M h m f) α β| ≤
        36*δ*(‖α‖+‖β‖)^4 := by
  obtain ⟨hf₁,hf₂⟩ := Quartic.axial_sources D.valid hf
  obtain ⟨a₁,a₂,a₃⟩ := sizesK α β
  obtain ⟨b₁,b₂,b₃⟩ := sizesW α β
  obtain ⟨p,hp,ha⟩ := evaluated D.calibration D.valid D.zero hf₁ hf₂ (axial_realK ..) h₁ a₁ a₂ a₃
  obtain ⟨q,hq,hb⟩ := evaluated D.calibration D.valid D.twice hf₁ hf₂ (axial_realK ..) h₂ b₁ b₂ b₃
  rw [← axial_squareK] at hp
  rw [← axial_squareW] at hq
  refine ⟨_,⟨p,q,hp,hq,rfl⟩,?_⟩
  rw [ModeProduct.axial_self,axial_joint,← combine]
  rw [abs_le] at ha hb ⊢
  unfold cap at ha hb
  constructor <;> linarith only [ha,hb]

lemma axial_quartic_law (D : Setting v S M L ψ) :
    ∀ K > (0 : ℝ), ∃ a > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ n m, CenterAt L h n m →
      ∀ u w, ∃ Q, AxialRealQuartic v M h m (twoWave (ψ h n m) u w) Q ∧
        |Q - quartic (axial_coeffB v M ψ h n m) (axial_coeffC v M ψ h n m) u w| ≤
          a*h^K*(‖u‖+‖w‖)^4 := by
  intro K _
  refine ⟨36,by norm_num,?_⟩
  filter_upwards [Quartic.centers D.cal D.smooth D.torus D.waves D.split,ModeProduct.axial_cross D K]
    with h hi hj n m hc
  exact axial_expansion (hi _ _ hc).1 (hi _ _ hc).2 (hj _ _ hc).1 (hj _ _ hc).2
end Corner.ModePolar

-- Fibre-weighted version of Resonant.ModeSign.Reduce
namespace Corner.ModeSign
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ModeTrial (density Moments axial_limitB axial_limitC)
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling} {S : Meridian.Scale}
  {a b c r s h t x y z d l ε u w : ℝ} {J₀ : Line}
open ModeGap (Setting Track)
open ModeProduct (axial_coeffB axial_coeffC)
open Away (Regime)
variable {ι : Type} {R : Regime ι} {N P : ι → ℕ} {K : Set ℝ}
  {X Y Z : ι → ℝ}

def AxialPoles (v : Normal) (M : Cylinder) (L : Levels) (ψ : Traveling) :=
  ∃ c > 0, ∀ (R : Regime ℕ) [R.l.NeBot] (N P : ℕ → ℕ) (s : ℝ),
    ModeGap.Along R L N P → Track R v M N P s → (s = 1/4 ∨ s = 3/4) →
      ∀ᶠ i in R.l, Safe c (R.h i) (axial_coeffB v M ψ (R.h i) (N i) (P i))
        (axial_coeffC v M ψ (R.h i) (N i) (P i))

lemma axial_safe (D : Setting v S M L ψ) (h : ModeGap.Along R L N P)
    (hs : Track R v M N P s) (h₁ : s ≠ 1/4) (h₂ : s ≠ 3/4) (c : ℝ) :
    ∀ᶠ i in R.l, Safe c (R.h i) (axial_coeffB v M ψ (R.h i) (N i) (P i))
      (axial_coeffC v M ψ (R.h i) (N i) (P i)) := by
  obtain ⟨J₀,H⟩ := axial_law D.cal D.smooth
  have hx := ModeTrial.axial_self_limit D h hs H.star
  have hy := ModeTrial.axial_joint_limit D h hs h₁ h₂ H.moments
  have ht := (R.zero.pow 8).const_mul c
  rw [zero_pow (by decide),mul_zero] at ht
  obtain ⟨ha,hb⟩ := H.nonzero hs.interval h₁ h₂
  have hu := ht.eventually_lt ((hx.add hy).abs) (abs_pos.mpr ha)
  have hw := ht.eventually_lt ((hx.sub hy).abs) (abs_pos.mpr hb)
  exact (hu.and hw).mono fun _ hi => ⟨hi.1.le,hi.2.le⟩

lemma axial_interaction (D : Setting v S M L ψ) (hp : AxialPoles v M L ψ) :
    AxialInteraction v M L ψ := by
  obtain ⟨b,hb,_⟩ := Quartic.axial_bstar D.cal D.smooth
  obtain ⟨c,hc,hp⟩ := hp
  refine ⟨b,hb,c,hc,axial_coeffB v M ψ,axial_coeffC v M ψ,?_,ModeTrial.axial_convergence D hb,
    ModePolar.axial_quartic_law D,axial_sector D⟩
  have hh : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n m, CenterAt L h n m →
      Safe c h (axial_coeffB v M ψ h n m) (axial_coeffC v M ψ h n m) := by
    apply ModeGap.all_centers D
    intro R _ N P s h hs
    by_cases he : s = 1/4 ∨ s = 3/4
    · exact hp R N P s h hs he
    push Not at he
    exact axial_safe D h hs he.1 he.2 c
  filter_upwards [ModeProduct.axial_centers D,hh] with h hi hj n m hnm
  exact ⟨hi _ _ hnm,hj _ _ hnm⟩
end Corner.ModeSign
