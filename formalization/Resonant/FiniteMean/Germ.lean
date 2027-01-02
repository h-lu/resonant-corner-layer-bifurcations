module
public import Resonant.FiniteMean.Bulk
@[expose] public noncomputable section
namespace Corner.FiniteMean
open Set Filter Topology Metric
open scoped ContDiff Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open RefBuild Physical Annulus
variable {N : ℕ} {d : Data N} {D K O A : Set (E N)} {x y : E N}
  {v : Normal} {p : Pulses N} {U V : Family N} {g f φ ψ : Field N} {χ χ₁ χ₂ : Line}
  {i j n k l J : ℕ} {a b c ρ r s t h C L γ ε P : ℝ}
  {H : ℕ → ℝ} {Y : Set (Field N)} {u w : Controls}
  {F G : Controls → Family N} {R S : Controls → ℝ}

lemma open_germ (he : U =ᶠ[𝓝[>] (0:ℝ)] V) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), U =ᶠ[𝓝 h] V := by
  obtain ⟨b,hb,he⟩ := (nhdsGT_basis 0).mem_iff.mp he
  filter_upwards [Ioo_mem_nhdsGT hb] with h hh
  filter_upwards [isOpen_Ioo.eventually_mem hh] with t ht
  exact he ht

lemma trans_log {F : Family N → ℝ → ℝ}
    (he : U =ᶠ[𝓝 h] V) (hf : ∀ R S t, R t = S t → F R t = F S t) (l : ℕ) :
    logD l (F U) h = logD l (F V) h :=
  log_congr (he.mono fun t ht => hf _ _ t ht) l

lemma residual_germ (d : Data N) (he : U =ᶠ[𝓝 h] V) (l : ℕ) :
    logs l (Corner.residual d U) h = logs l (Corner.residual d V) h := by
  funext x
  exact trans_log (F := fun R t => Corner.residual d R t x) he
    (fun R S t ht => by rw [Corner.residual,Corner.residual,ht]) l

lemma smooth_germ (he : U =ᶠ[𝓝[>] (0:ℝ)] V) (hu : SmoothN d U) : SmoothN d V := by
  filter_upwards [hu,open_germ he] with h hh he
  refine ⟨he.eq_of_nhds ▸ hh.1,fun x hx => ?_⟩
  apply (hh.2 x hx).congr_of_eventuallyEq
  filter_upwards [(continuousAt_fst : ContinuousAt Prod.fst (h,x)).eventually he] with z hz
  exact congrFun (Eq.symm hz) z.2

lemma flat_germ (he : U =ᶠ[𝓝[>] (0:ℝ)] V) (hu : ResidualFlat d U) : ResidualFlat d V := by
  intro i
  change FlatOn d univ (logs i (Corner.residual d V)) 0
  have ht := (open_germ he).mono fun _ hh => residual_germ d hh i
  constructor
  · filter_upwards [(hu i).1,ht] with h hh hr h'
    rw [← hr]
    exact hh h'
  intro j K hK
  obtain ⟨C,hc,hb⟩ := (hu i).2 j K hK
  refine ⟨C,hc,?_⟩
  filter_upwards [hb,ht] with h hh hr h'
  rw [← hr]
  exact hh h'

lemma weights_germ (he : U =ᶠ[𝓝[>] (0:ℝ)] V) (hu : Weights d U) : Weights d V := by
  obtain ⟨c,hc,C,hC,hu⟩ := hu
  refine ⟨c,hc,C,hC,?_⟩
  filter_upwards [hu,open_germ he] with h hh ht x hx
  have hf : (fun t => Z d U t x) =ᶠ[𝓝 h] fun t => Z d V t x :=
    ht.mono fun _ hs => by simp only [Z,hs]
  rw [← log_congr hf 1,show Z d V h x = Z d U h x from hf.eq_of_nhds.symm]
  exact hh _ hx

lemma expansion_germ {W : Coeff N} (he : U =ᶠ[𝓝[>] (0:ℝ)] V)
    (hu : Expansion v d D U W) : Expansion v d D V W := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hu
  refine ⟨h₁,h₂,h₃,fun l i j k => ?_⟩
  obtain ⟨C,hC,hu⟩ := h₄ l i j k
  refine ⟨C,hC,?_⟩
  filter_upwards [hu,open_germ he] with h hh ht y hy s hs
  have hl (z : E N) : (fun u => logD i (fun t => jetError d V W l t z u) h) =
      fun u => logD i (fun t => jetError d U W l t z u) h := by
    funext u
    exact log_congr (ht.symm.mono fun _ he => by simp only [jetError,Z,he]) _
  simp only [hl]
  exact hh y hy s hs



lemma composite_germ (he : U =ᶠ[𝓝[>] (0:ℝ)] V)
    (hu : Composite v d D U χ₁ χ₂ b) : Composite v d D V χ₁ χ₂ b := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hu
  refine ⟨h₁,h₂,h₃,?_,?_,?_⟩
  · intro i j
    obtain ⟨C,hC,hu⟩ := h₄ i j
    refine ⟨C,hC,?_⟩
    filter_upwards [hu,open_germ he] with h hh ht y hy r hr
    have hl : (fun z => logD i (fun t => traceError d (V t) r z - innerTerm v d D χ₁ t z r) h) =
        fun z => logD i (fun t => traceError d (U t) r z - innerTerm v d D χ₁ t z r) h := by
      funext z
      exact log_congr (ht.symm.mono fun _ he => by simp only [he]) _
    rw [hl]
    exact hh y hy r hr
  · intro i
    obtain ⟨C,hC,hu⟩ := h₅ i
    refine ⟨C,hC,?_⟩
    filter_upwards [hu,open_germ he] with h hh ht z hz ν hν s hs
    dsimp only
    apply le_trans (le_of_eq (congrArg abs (log_congr _ i))) (hh z hz ν hν s hs)
    exact ht.symm.mono fun _ he => by simp only [he]
  intro i
  obtain ⟨C,hC,hu⟩ := h₆ i
  refine ⟨C,hC,?_⟩
  filter_upwards [hu,open_germ he] with h hh ht x hx h'
  apply le_trans (le_of_eq (congrArg abs (log_congr _ i))) (hh x hx h')
  exact ht.symm.mono fun _ he => by simp only [he]

lemma ref_germ (he : U =ᶠ[𝓝[>] (0:ℝ)] V) (hu : Reference v d D U) :
    Reference v d D V := by
  obtain ⟨hs,hf,hw,⟨W,hW⟩,χ,χb,b,hc⟩ := hu
  exact ⟨smooth_germ he hs,flat_germ he hf,weights_germ he hw,⟨W,expansion_germ he hW⟩,
    χ,χb,b,composite_germ he hc⟩

def extend (χ : Line) (a : ℝ) (U V : Family N) := V + taper χ (a/4) * (U-V)

lemma ref_extend (hc : Cut χ₁ 1) (hu : Reference v d D U) (a : ℝ) (V : Family N) :
    Reference v d D (extend χ₁ a U V) := by
  refine ref_germ ?_ hu
  filter_upwards [taper_on hc (a/4) (U-V)] with h hh
  rw [extend,Pi.add_apply,hh,Pi.sub_apply,add_sub_cancel]

lemma extend_eq (hc : Cut χ₁ 1) (ha : 0 < a) (hh : a/2 ≤ h) (U V : Family N) :
    extend χ₁ a U V =ᶠ[𝓝 h] V := by
  filter_upwards [taper_off hc (by positivity : 0 < a/4) (by linarith : a/4 < h) (U-V)]
    with s hs
  rw [extend,Pi.add_apply,← hs,Pi.zero_apply,add_zero]


end Corner.FiniteMean
