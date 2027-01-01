module
public import Resonant.PulseEntry.Expansion
public import Resonant.NormalODE.ReadTrace

@[expose] public noncomputable section
namespace Corner.PulseEntry
open Set Filter Topology Metric
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open RefBuild PulseScale
variable {N n i j k l : ℕ} {ι : Type} {K O S : Set (E N)} {x y : E N}
  {ρ p q : Field N} {a b c h r s t A B C : ℝ} {o : Option (Fin N)}
  {u v : Family N}
open PulseBatch
variable {f g w z : Batch ι N} {α : PulseBatch.Letter N} {e : ι}
open Outside Physical
variable {d : Data N} {T : Collar d} {P Q : ι → Field N} {D : Set (E N)}
  {m : ℕ} {U V : Family N} {χ : Line}
open PulseFlat Annulus
variable {p₀ : Pulses N} {γ : ℝ} {Y : Set (Field N)} {u₀ u₁ : Controls}
variable {J : Set (ℝ × E N)} {L : Layout d} {W : Coeff N} {ν : Normal} {η : Line}
open PulseIter
variable {G F : Batch ι N}
variable {X : Field N → Family N} {θ : Line} {δ : ℕ → ℝ}
open PulseEntry
variable {A₁ : ℝ → Field N} {f₁ : Line} {M : Field N → ℝ}
  {b₀ : Piece ν d D L W η K P Q U X}

def regularPart (T : Collar d) := {x ∈ region T | 0 < d.κ x}

lemma regular_open (hd : Geometry d) (T : Collar d) : IsOpen (regularPart T) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx,hk⟩
  have hg := smooth_grad (k := ∞)
    ((hd.gap_smooth x (subset_closure (T.local_info x hx).1)).of_le (by simp))
  exact ((region_open T).eventually_mem hx).and (hg.continuousAt.norm.eventually (lt_mem_nhds hk))

lemma regular_surface (hd : Geometry d) (T : Collar d) : d.surface ⊆ regularPart T :=
  fun _ hx => ⟨(T.near hd hx).self_of_nhds,hd.positive _ hx⟩

lemma normal_region (hd : Geometry d) (T : Collar d) :
    NormalODE.Region d (regularPart T ×ˢ (univ : Set ℝ)) := by
  refine ⟨(regular_open hd T).prod isOpen_univ,fun z hz => ?_⟩
  have hg := smooth_grad (k := ∞)
    ((hd.gap_smooth _ (subset_closure (T.local_info z.1 hz.1.1).1)).of_le (by simp))
  have hp : 0 < ‖gradient d.q z.1‖ := hz.1.2
  exact ((hg.norm ℝ (norm_pos_iff.mp hp)).inv hp.ne').smul hg

lemma compare_weight (s : ℝ) (m : ℤ) :
    (1+|s|)^m ≤ (2:ℝ)^m.toNat * (Real.sqrt (1+s^2))^m := by
  have he : 0 < Real.sqrt (1+s^2) := by positivity
  have hf : Real.sqrt (1+s^2) ≤ 1+|s| :=
    (Real.sqrt_le_iff).mpr ⟨by positivity,by nlinarith [sq_abs s,abs_nonneg s]⟩
  rw [← div_le_iff₀ (zpow_pos he _),← div_zpow]
  refine (zpow_le_zpow_right₀ ((one_le_div he).mpr hf) (Int.self_le_toNat m)).trans ?_
  rw [zpow_natCast]
  exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ he).mpr (br_le s)) _

lemma central_weight (hd : Geometry d) (hw : Tube ν d D T W) (l j k : ℕ) :
    ∃ C > 0, ∀ y ∈ d.surface, ∀ s : ℝ,
      covNorm d (fun z => iteratedDeriv k (central T W l z) s) j y ≤
        C*(Real.sqrt (1+s^2))^((l : ℤ)+1-k) := by
  let R := regularPart T ×ˢ (univ : Set ℝ)
  let Y := central T W l
  have ho := normal_region hd T
  have hb : NormalODE.Both R (l+1) (Y ∘ Prod.fst) :=
    fun σ hσ => pull_symbol ((hw.centered hd l) σ hσ) ho.op
      (fun _ _ => contDiffAt_fst) (fun _ hz => hz.1.1)
  have hk : d.surface ×ˢ ({0} : Set ℝ) ⊆ R := prod_mono (regular_surface hd T) (subset_univ _)
  obtain ⟨C,hC,hb⟩ := ho.mixed_weight hb.reg hk (hd.surface_compact.prod isCompact_singleton)
    (hb.line k).bound j 0
  let m : ℤ := l+1-k
  refine ⟨C*2^m.toNat,by positivity,fun y hy s => ?_⟩
  have he := hb (y,0) ⟨hy,rfl⟩ s trivial (fun _ => 0) (by simp)
  simp only [ParamMixed,Mixed,iteratedFDeriv_zero_apply,Function.comp_apply] at he
  exact he.trans ((mul_le_mul_of_nonneg_left (compare_weight s m) hC.le).trans_eq
    (mul_assoc ..).symm)

lemma Piece.coefficients (b₀ : Piece ν d D L W η K P Q U X) (l j k : ℕ) :
    ∃ C > 0, ∀ y ∈ d.surface, ∀ s : ℝ,
      LineField d d.surface (fun _ z => iteratedDeriv k (central L.T W l z) s)
        (fun f => covNorm d f j y) (C*(Real.sqrt (1+s^2))^((l : ℤ)+1-k)) := by
  obtain ⟨C,hC,hb⟩ := central_weight b₀.geom b₀.prep.tube l j k
  refine ⟨C,hC,fun y hy s => stationary_bound ?_ (fun _ _ _ => EventuallyEq.rfl) hy (hb y hy s)⟩
  exact fun _ hz => ((b₀.prep.tube.centered b₀.geom l).line k).reg.at_s
    (regular_surface b₀.geom L.T hz).1 _


end Corner.PulseEntry
