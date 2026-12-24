import OMAStatements.S_srs_gebhardt_20

-- Credit: @SkylerIreland (original proof), @lee-pedri (shorter proof)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/350227
-- The prefix machine and reverse-digit idea are adapted from the original proof.
-- Restrict to a closed component and merge compatible states. Put base-five digits
-- directly on transitions, solving the weak and strict inequalities simultaneously.
-- Store only the 574 unequal pairs needed by the simulation, in sparse rows.

open OMA.S_srs_gebhardt_20

namespace Gebhardt20

abbrev size : Nat := 217

-- Little-endian fields, indexed by state then input bit.
def go (x : Nat) (a : Fin 2) : Nat :=
  ((12174071943719020800854984940842416768750713848398271971966659008412454519917946253583294392793583244736829433351897912492174182578899919975541415921575132722101735034607322244408311206625266912785374843937508396362634817857061252230209020983532501855040414504577258340563501382764002645225155568548548729953545137063441983624692474726829957707953802550733394790489391933419388064035559458407125176636429709485216366251218287846112598679074079878467496726763388378878535946724431449892049800479284742665681204896948693612859067025064723783955152809447490591966138910832941943622974911686781057878078759909438331785693763036172336560257216695306202962318013238516028717690536091503069378627493325987438087316095407862528810823893343984420544362301243114660583296376584795972833084023836179267767436296933306995617513696005867486987907120378620644072579219579748775268971768449003714372315709381670990126300265742262317311679351675985136707571891133212270560568549247340439162774713342346065904826437857051799307498710222901844313250107044063739905 >>> (8 * (2*x + a.val))) % 256) % size

def digit (x : Nat) (a : Fin 2) : Nat :=
  (10913507909131159685695898538666040019073127699008744256724302797463230140757833412700156617742722664046426136411520650564375406515926466220789989533411109112679029133646574834106845044243481788017907111105456662346691387195557686506537206367034078826350611664264180021475169244028071457583557720840686346805935434775738607033168394589444388669844087437026040908582896656942150031960646423265 >>> (3 * (2*x + a.val))) % 8

-- Row x occupies the half-open interval from off x to off (x+1).
def off (x : Nat) : Nat :=
  (98724923564185081798278756300754546007780081074063165837793340650188251129709681996545759608253935061817032742916709821164272725356189143250857112671283127323979375969451456518974947971743372979182096956483163946360161945984329565051332363994370883489755253880010773933307967411718770327825167252230507980194696668195759357169976817730840992283015684839101700153570108343155400780384202458941928500118414383371127048509157648159186264653115510542321851565786402793750803963542006068016542505957545315761242493266068564185100877241218569845423597255073888064901613651003162429617001695958053010056121530973162357853689910710141196039573698535365766060972032 >>> (10 * x)) % 1024

def count (x : Nat) := off (x+1) - off x

def dst (x i : Nat) : Nat :=
  (165013235846374591075559513615985439914867574963101558121099190717119261053977708999825209411856795602926808581661752260729326591208505433032156033964498185635867019815978814596446551364424919018714603603750122318344464485568164619247211400126155608283429402850731027391975621007487360677723290456269637337783258517304362075954914000321624160240429024338129700907705121965297640879195838106781249584395814373797095859417200423235445290553479390472220088959939166689721070446796338489911441236908363997630678507122808221149208749677956286776861209336582656747454372129724058499005490917185757883387823499942805250551338711139477354974076138054793144250246932977651455656522363109995481132977863926686700012796573353882697565776507335043152470983603982918460905030338066788824611797649156722946551620917103880890683234904166250180784540740738798958092954572662178480964787187352223501874213664596586292084036814275423351528625247619835172979459851628003107729939135472818964834292510278768802472649806942481962823022834409591597581782895812942322668015290326875989215321120067530483437225000442875015658246298389356369830550263346171339562951147285950760802295181896437704112492110679205191047428043819542172476793999243431253366518595478571182435262378287039930464199991310808164369608028015905953462178521915677314581270622561992249134369517339048013166303502044908185685749437444386 >>> (8 * (off x + i))) % 256

def every : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n+1, p => every n p && p n

theorem spec {n : Nat} {p : Nat → Bool} :
    every n p = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [every]
  | succ n ih =>
    rw [every, Bool.and_eq_true, ih]
    exact Nat.forall_lt_succ_right.symm

def rel (x y : Nat) : Bool :=
  x == y || (decide (x < size) && !every (count x) (fun i => dst x i != y))

def compatible (x y : Nat) (a : Fin 2) : Bool :=
  decide (digit y a ≤ digit x a) && rel (go x a) (go y a)

def weight (x : Nat) : Word → Nat
  | [] => 0
  | a :: w => digit x a + 5 * weight (go x a) w

def good (x : Nat) (l r : Word) : Bool :=
  decide (weight x r < weight x l) && rel (l.foldl go x) (r.foldl go x)

-- Check both local rewrites and closure of the simulation under each bit.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem certificate : every size (fun x =>
    good x [0,0,0,0] [1,0,1,1] && good x [1,0,0,1] [0,1,0,0] &&
    every (count x) (fun i =>
      compatible x (dst x i) 0 && compatible x (dst x i) 1)) = true := by
  decide +kernel

-- Related states read any common suffix without increasing its weight.
theorem weak {x y : Nat} (h : rel x y = true) (v : Word) :
    weight y v ≤ weight x v := by
  induction v generalizing x y with
  | nil => exact Nat.le_refl 0
  | cons a v ih =>
    by_cases e : x = y
    · exact e ▸ Nat.le_refl _
    have hx : x < size ∧ ∃ i < count x, dst x i = y := by
      simpa [rel, e, ← Bool.not_eq_true, spec] using h
    obtain ⟨b,i,hi,rfl⟩ := hx
    have hc := (Bool.and_eq_true_iff.mp (spec.mp certificate x b)).2
    have hab := Bool.and_eq_true_iff.mp (spec.mp hc i hi)
    have ha : compatible x (dst x i) a = true := by
      have : a = 0 ∨ a = 1 := by omega
      rcases this with rfl | rfl
      · exact hab.1
      · exact hab.2
    have pair := Bool.and_eq_true_iff.mp ha
    exact Nat.add_le_add (of_decide_eq_true pair.1) (Nat.mul_le_mul_left 5 (ih pair.2))

-- The changed block loses weight strictly. The suffix cannot offset that loss,
-- and a common prefix preserves the inequality by multiplying it by powers of five.
theorem drop (u v l r : Word) (hr : (l,r) ∈ rules) (x : Nat) (hx : x < size) :
    weight x (u ++ r ++ v) < weight x (u ++ l ++ v) := by
  induction u generalizing x with
  | cons a u ih =>
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left
      (ih (go x a) (Nat.mod_lt _ (by decide))) (by decide)) _
  | nil =>
    have h : good x l r = true := by
      have hg := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (spec.mp certificate x hx)).1
      simp [rules] at hr
      rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hg.1
      · exact hg.2
    have hs := Bool.and_eq_true_iff.mp h
    have h₁ := of_decide_eq_true hs.1
    have h₂ := weak hs.2 v
    simp [rules] at hr
    rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      simp only [List.nil_append, List.cons_append, weight, List.foldl_cons,
        List.foldl_nil] at h₁ h₂ ⊢ <;> omega

end Gebhardt20

open Gebhardt20

theorem OMA.solution : type_of% @OMA.S_srs_gebhardt_20.main := by
  rintro ⟨f,h⟩
  have dec (n : Nat) : weight 0 (f (n+1)) < weight 0 (f n) := by
    obtain ⟨u,v,l,r,hr,hs,ht⟩ := h n
    rw [hs,ht]
    exact Gebhardt20.drop u v l r hr 0 (by decide)
  have bound (n : Nat) : weight 0 (f n) + n ≤ weight 0 (f 0) := by
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih => have := dec n; omega
  have := bound (weight 0 (f 0) + 1)
  omega
