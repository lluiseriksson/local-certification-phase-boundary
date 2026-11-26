// Lean compiler output
// Module: LocalCertPhase
// Imports: public import Init public meta import Init
#include <lean/lean.h>
#if defined(__clang__)
#pragma clang diagnostic ignored "-Wunused-parameter"
#pragma clang diagnostic ignored "-Wunused-label"
#elif defined(__GNUC__) && !defined(__CLANG__)
#pragma GCC diagnostic ignored "-Wunused-parameter"
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-but-set-variable"
#endif
#ifdef __cplusplus
extern "C" {
#endif
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* lean_int_add(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Int_pow(lean_object*, lean_object*);
lean_object* lean_int_mul(lean_object*, lean_object*);
lean_object* lean_int_sub(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_local__cert__phase_LocalCertPhase_binom(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_local__cert__phase_LocalCertPhase_binom___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_local__cert__phase_LocalCertPhase_sumNat(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_local__cert__phase_LocalCertPhase_sumNat___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_local__cert__phase_LocalCertPhase_sumInt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_local__cert__phase_LocalCertPhase_sumInt___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_local__cert__phase___private_LocalCertPhase_0__LocalCertPhase_binom_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_local__cert__phase___private_LocalCertPhase_0__LocalCertPhase_binom_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_local__cert__phase___private_LocalCertPhase_0__LocalCertPhase_binom_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_local__cert__phase___private_LocalCertPhase_0__LocalCertPhase_binom_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_local__cert__phase___private_LocalCertPhase_0__LocalCertPhase_sumNat_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_local__cert__phase___private_LocalCertPhase_0__LocalCertPhase_sumNat_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_local__cert__phase___private_LocalCertPhase_0__LocalCertPhase_sumNat_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_local__cert__phase___private_LocalCertPhase_0__LocalCertPhase_sumNat_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t lp_local__cert__phase_LocalCertPhase_secondRegimeDenomScaled___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_local__cert__phase_LocalCertPhase_secondRegimeDenomScaled___closed__0;
static lean_once_cell_t lp_local__cert__phase_LocalCertPhase_secondRegimeDenomScaled___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_local__cert__phase_LocalCertPhase_secondRegimeDenomScaled___closed__1;
LEAN_EXPORT lean_object* lp_local__cert__phase_LocalCertPhase_secondRegimeDenomScaled(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_local__cert__phase_LocalCertPhase_secondRegimeDenomScaled___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_local__cert__phase_LocalCertPhase_binom(lean_object* v_x_1_, lean_object* v_x_2_){
_start:
{
lean_object* v_zero_3_; uint8_t v_isZero_4_; 
v_zero_3_ = lean_unsigned_to_nat(0u);
v_isZero_4_ = lean_nat_dec_eq(v_x_2_, v_zero_3_);
if (v_isZero_4_ == 1)
{
lean_object* v___x_5_; 
v___x_5_ = lean_unsigned_to_nat(1u);
return v___x_5_;
}
else
{
uint8_t v_isZero_6_; 
v_isZero_6_ = lean_nat_dec_eq(v_x_1_, v_zero_3_);
if (v_isZero_6_ == 1)
{
return v_zero_3_;
}
else
{
lean_object* v_one_7_; lean_object* v_n_8_; lean_object* v_n_9_; lean_object* v___x_10_; lean_object* v___x_11_; lean_object* v___x_12_; lean_object* v___x_13_; 
v_one_7_ = lean_unsigned_to_nat(1u);
v_n_8_ = lean_nat_sub(v_x_2_, v_one_7_);
v_n_9_ = lean_nat_sub(v_x_1_, v_one_7_);
v___x_10_ = lp_local__cert__phase_LocalCertPhase_binom(v_n_9_, v_n_8_);
v___x_11_ = lean_nat_add(v_n_8_, v_one_7_);
lean_dec(v_n_8_);
v___x_12_ = lp_local__cert__phase_LocalCertPhase_binom(v_n_9_, v___x_11_);
lean_dec(v___x_11_);
lean_dec(v_n_9_);
v___x_13_ = lean_nat_add(v___x_10_, v___x_12_);
lean_dec(v___x_12_);
lean_dec(v___x_10_);
return v___x_13_;
}
}
}
}
LEAN_EXPORT lean_object* lp_local__cert__phase_LocalCertPhase_binom___boxed(lean_object* v_x_14_, lean_object* v_x_15_){
_start:
{
lean_object* v_res_16_; 
v_res_16_ = lp_local__cert__phase_LocalCertPhase_binom(v_x_14_, v_x_15_);
lean_dec(v_x_15_);
lean_dec(v_x_14_);
return v_res_16_;
}
}
LEAN_EXPORT lean_object* lp_local__cert__phase_LocalCertPhase_sumNat(lean_object* v_f_17_, lean_object* v_x_18_){
_start:
{
lean_object* v_zero_19_; uint8_t v_isZero_20_; 
v_zero_19_ = lean_unsigned_to_nat(0u);
v_isZero_20_ = lean_nat_dec_eq(v_x_18_, v_zero_19_);
if (v_isZero_20_ == 1)
{
lean_object* v___x_21_; 
v___x_21_ = lean_apply_1(v_f_17_, v_zero_19_);
return v___x_21_;
}
else
{
lean_object* v_one_22_; lean_object* v_n_23_; lean_object* v___x_24_; lean_object* v___x_25_; lean_object* v___x_26_; lean_object* v___x_27_; 
v_one_22_ = lean_unsigned_to_nat(1u);
v_n_23_ = lean_nat_sub(v_x_18_, v_one_22_);
lean_inc_ref(v_f_17_);
v___x_24_ = lp_local__cert__phase_LocalCertPhase_sumNat(v_f_17_, v_n_23_);
v___x_25_ = lean_nat_add(v_n_23_, v_one_22_);
lean_dec(v_n_23_);
v___x_26_ = lean_apply_1(v_f_17_, v___x_25_);
v___x_27_ = lean_nat_add(v___x_24_, v___x_26_);
lean_dec(v___x_26_);
lean_dec(v___x_24_);
return v___x_27_;
}
}
}
LEAN_EXPORT lean_object* lp_local__cert__phase_LocalCertPhase_sumNat___boxed(lean_object* v_f_28_, lean_object* v_x_29_){
_start:
{
lean_object* v_res_30_; 
v_res_30_ = lp_local__cert__phase_LocalCertPhase_sumNat(v_f_28_, v_x_29_);
lean_dec(v_x_29_);
return v_res_30_;
}
}
LEAN_EXPORT lean_object* lp_local__cert__phase_LocalCertPhase_sumInt(lean_object* v_f_31_, lean_object* v_x_32_){
_start:
{
lean_object* v_zero_33_; uint8_t v_isZero_34_; 
v_zero_33_ = lean_unsigned_to_nat(0u);
v_isZero_34_ = lean_nat_dec_eq(v_x_32_, v_zero_33_);
if (v_isZero_34_ == 1)
{
lean_object* v___x_35_; 
v___x_35_ = lean_apply_1(v_f_31_, v_zero_33_);
return v___x_35_;
}
else
{
lean_object* v_one_36_; lean_object* v_n_37_; lean_object* v___x_38_; lean_object* v___x_39_; lean_object* v___x_40_; lean_object* v___x_41_; 
v_one_36_ = lean_unsigned_to_nat(1u);
v_n_37_ = lean_nat_sub(v_x_32_, v_one_36_);
lean_inc_ref(v_f_31_);
v___x_38_ = lp_local__cert__phase_LocalCertPhase_sumInt(v_f_31_, v_n_37_);
v___x_39_ = lean_nat_add(v_n_37_, v_one_36_);
lean_dec(v_n_37_);
v___x_40_ = lean_apply_1(v_f_31_, v___x_39_);
v___x_41_ = lean_int_add(v___x_38_, v___x_40_);
lean_dec(v___x_40_);
lean_dec(v___x_38_);
return v___x_41_;
}
}
}
LEAN_EXPORT lean_object* lp_local__cert__phase_LocalCertPhase_sumInt___boxed(lean_object* v_f_42_, lean_object* v_x_43_){
_start:
{
lean_object* v_res_44_; 
v_res_44_ = lp_local__cert__phase_LocalCertPhase_sumInt(v_f_42_, v_x_43_);
lean_dec(v_x_43_);
return v_res_44_;
}
}
LEAN_EXPORT lean_object* lp_local__cert__phase___private_LocalCertPhase_0__LocalCertPhase_binom_match__1_splitter___redArg(lean_object* v_x_45_, lean_object* v_x_46_, lean_object* v_h__1_47_, lean_object* v_h__2_48_, lean_object* v_h__3_49_){
_start:
{
lean_object* v_zero_50_; uint8_t v_isZero_51_; 
v_zero_50_ = lean_unsigned_to_nat(0u);
v_isZero_51_ = lean_nat_dec_eq(v_x_46_, v_zero_50_);
if (v_isZero_51_ == 1)
{
lean_object* v___x_52_; 
lean_dec(v_h__3_49_);
lean_dec(v_h__2_48_);
v___x_52_ = lean_apply_1(v_h__1_47_, v_x_45_);
return v___x_52_;
}
else
{
lean_object* v_one_53_; lean_object* v_n_54_; uint8_t v_isZero_55_; 
lean_dec(v_h__1_47_);
v_one_53_ = lean_unsigned_to_nat(1u);
v_n_54_ = lean_nat_sub(v_x_46_, v_one_53_);
v_isZero_55_ = lean_nat_dec_eq(v_x_45_, v_zero_50_);
if (v_isZero_55_ == 1)
{
lean_object* v___x_56_; 
lean_dec(v_h__3_49_);
lean_dec(v_x_45_);
v___x_56_ = lean_apply_1(v_h__2_48_, v_n_54_);
return v___x_56_;
}
else
{
lean_object* v_n_57_; lean_object* v___x_58_; 
lean_dec(v_h__2_48_);
v_n_57_ = lean_nat_sub(v_x_45_, v_one_53_);
lean_dec(v_x_45_);
v___x_58_ = lean_apply_2(v_h__3_49_, v_n_57_, v_n_54_);
return v___x_58_;
}
}
}
}
LEAN_EXPORT lean_object* lp_local__cert__phase___private_LocalCertPhase_0__LocalCertPhase_binom_match__1_splitter___redArg___boxed(lean_object* v_x_59_, lean_object* v_x_60_, lean_object* v_h__1_61_, lean_object* v_h__2_62_, lean_object* v_h__3_63_){
_start:
{
lean_object* v_res_64_; 
v_res_64_ = lp_local__cert__phase___private_LocalCertPhase_0__LocalCertPhase_binom_match__1_splitter___redArg(v_x_59_, v_x_60_, v_h__1_61_, v_h__2_62_, v_h__3_63_);
lean_dec(v_x_60_);
return v_res_64_;
}
}
LEAN_EXPORT lean_object* lp_local__cert__phase___private_LocalCertPhase_0__LocalCertPhase_binom_match__1_splitter(lean_object* v_motive_65_, lean_object* v_x_66_, lean_object* v_x_67_, lean_object* v_h__1_68_, lean_object* v_h__2_69_, lean_object* v_h__3_70_){
_start:
{
lean_object* v_zero_71_; uint8_t v_isZero_72_; 
v_zero_71_ = lean_unsigned_to_nat(0u);
v_isZero_72_ = lean_nat_dec_eq(v_x_67_, v_zero_71_);
if (v_isZero_72_ == 1)
{
lean_object* v___x_73_; 
lean_dec(v_h__3_70_);
lean_dec(v_h__2_69_);
v___x_73_ = lean_apply_1(v_h__1_68_, v_x_66_);
return v___x_73_;
}
else
{
lean_object* v_one_74_; lean_object* v_n_75_; uint8_t v_isZero_76_; 
lean_dec(v_h__1_68_);
v_one_74_ = lean_unsigned_to_nat(1u);
v_n_75_ = lean_nat_sub(v_x_67_, v_one_74_);
v_isZero_76_ = lean_nat_dec_eq(v_x_66_, v_zero_71_);
if (v_isZero_76_ == 1)
{
lean_object* v___x_77_; 
lean_dec(v_h__3_70_);
lean_dec(v_x_66_);
v___x_77_ = lean_apply_1(v_h__2_69_, v_n_75_);
return v___x_77_;
}
else
{
lean_object* v_n_78_; lean_object* v___x_79_; 
lean_dec(v_h__2_69_);
v_n_78_ = lean_nat_sub(v_x_66_, v_one_74_);
lean_dec(v_x_66_);
v___x_79_ = lean_apply_2(v_h__3_70_, v_n_78_, v_n_75_);
return v___x_79_;
}
}
}
}
LEAN_EXPORT lean_object* lp_local__cert__phase___private_LocalCertPhase_0__LocalCertPhase_binom_match__1_splitter___boxed(lean_object* v_motive_80_, lean_object* v_x_81_, lean_object* v_x_82_, lean_object* v_h__1_83_, lean_object* v_h__2_84_, lean_object* v_h__3_85_){
_start:
{
lean_object* v_res_86_; 
v_res_86_ = lp_local__cert__phase___private_LocalCertPhase_0__LocalCertPhase_binom_match__1_splitter(v_motive_80_, v_x_81_, v_x_82_, v_h__1_83_, v_h__2_84_, v_h__3_85_);
lean_dec(v_x_82_);
return v_res_86_;
}
}
LEAN_EXPORT lean_object* lp_local__cert__phase___private_LocalCertPhase_0__LocalCertPhase_sumNat_match__1_splitter___redArg(lean_object* v_x_87_, lean_object* v_h__1_88_, lean_object* v_h__2_89_){
_start:
{
lean_object* v_zero_90_; uint8_t v_isZero_91_; 
v_zero_90_ = lean_unsigned_to_nat(0u);
v_isZero_91_ = lean_nat_dec_eq(v_x_87_, v_zero_90_);
if (v_isZero_91_ == 1)
{
lean_object* v___x_92_; lean_object* v___x_93_; 
lean_dec(v_h__2_89_);
v___x_92_ = lean_box(0);
v___x_93_ = lean_apply_1(v_h__1_88_, v___x_92_);
return v___x_93_;
}
else
{
lean_object* v_one_94_; lean_object* v_n_95_; lean_object* v___x_96_; 
lean_dec(v_h__1_88_);
v_one_94_ = lean_unsigned_to_nat(1u);
v_n_95_ = lean_nat_sub(v_x_87_, v_one_94_);
v___x_96_ = lean_apply_1(v_h__2_89_, v_n_95_);
return v___x_96_;
}
}
}
LEAN_EXPORT lean_object* lp_local__cert__phase___private_LocalCertPhase_0__LocalCertPhase_sumNat_match__1_splitter___redArg___boxed(lean_object* v_x_97_, lean_object* v_h__1_98_, lean_object* v_h__2_99_){
_start:
{
lean_object* v_res_100_; 
v_res_100_ = lp_local__cert__phase___private_LocalCertPhase_0__LocalCertPhase_sumNat_match__1_splitter___redArg(v_x_97_, v_h__1_98_, v_h__2_99_);
lean_dec(v_x_97_);
return v_res_100_;
}
}
LEAN_EXPORT lean_object* lp_local__cert__phase___private_LocalCertPhase_0__LocalCertPhase_sumNat_match__1_splitter(lean_object* v_motive_101_, lean_object* v_x_102_, lean_object* v_h__1_103_, lean_object* v_h__2_104_){
_start:
{
lean_object* v_zero_105_; uint8_t v_isZero_106_; 
v_zero_105_ = lean_unsigned_to_nat(0u);
v_isZero_106_ = lean_nat_dec_eq(v_x_102_, v_zero_105_);
if (v_isZero_106_ == 1)
{
lean_object* v___x_107_; lean_object* v___x_108_; 
lean_dec(v_h__2_104_);
v___x_107_ = lean_box(0);
v___x_108_ = lean_apply_1(v_h__1_103_, v___x_107_);
return v___x_108_;
}
else
{
lean_object* v_one_109_; lean_object* v_n_110_; lean_object* v___x_111_; 
lean_dec(v_h__1_103_);
v_one_109_ = lean_unsigned_to_nat(1u);
v_n_110_ = lean_nat_sub(v_x_102_, v_one_109_);
v___x_111_ = lean_apply_1(v_h__2_104_, v_n_110_);
return v___x_111_;
}
}
}
LEAN_EXPORT lean_object* lp_local__cert__phase___private_LocalCertPhase_0__LocalCertPhase_sumNat_match__1_splitter___boxed(lean_object* v_motive_112_, lean_object* v_x_113_, lean_object* v_h__1_114_, lean_object* v_h__2_115_){
_start:
{
lean_object* v_res_116_; 
v_res_116_ = lp_local__cert__phase___private_LocalCertPhase_0__LocalCertPhase_sumNat_match__1_splitter(v_motive_112_, v_x_113_, v_h__1_114_, v_h__2_115_);
lean_dec(v_x_113_);
return v_res_116_;
}
}
static lean_object* _init_lp_local__cert__phase_LocalCertPhase_secondRegimeDenomScaled___closed__0(void){
_start:
{
lean_object* v___x_117_; lean_object* v___x_118_; 
v___x_117_ = lean_unsigned_to_nat(2u);
v___x_118_ = lean_nat_to_int(v___x_117_);
return v___x_118_;
}
}
static lean_object* _init_lp_local__cert__phase_LocalCertPhase_secondRegimeDenomScaled___closed__1(void){
_start:
{
lean_object* v___x_119_; lean_object* v___x_120_; 
v___x_119_ = lean_unsigned_to_nat(1u);
v___x_120_ = lean_nat_to_int(v___x_119_);
return v___x_120_;
}
}
LEAN_EXPORT lean_object* lp_local__cert__phase_LocalCertPhase_secondRegimeDenomScaled(lean_object* v_r_121_, lean_object* v_d_122_){
_start:
{
lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; lean_object* v___x_127_; lean_object* v___x_128_; lean_object* v___x_129_; lean_object* v___x_130_; lean_object* v___x_131_; lean_object* v___x_132_; lean_object* v___x_133_; lean_object* v___x_134_; lean_object* v___x_135_; lean_object* v___x_136_; lean_object* v___x_137_; lean_object* v___x_138_; lean_object* v___x_139_; lean_object* v___x_140_; lean_object* v___x_141_; lean_object* v___x_142_; 
v___x_123_ = lean_unsigned_to_nat(2u);
v___x_124_ = lean_obj_once(&lp_local__cert__phase_LocalCertPhase_secondRegimeDenomScaled___closed__0, &lp_local__cert__phase_LocalCertPhase_secondRegimeDenomScaled___closed__0_once, _init_lp_local__cert__phase_LocalCertPhase_secondRegimeDenomScaled___closed__0);
v___x_125_ = lean_unsigned_to_nat(1u);
v___x_126_ = lean_obj_once(&lp_local__cert__phase_LocalCertPhase_secondRegimeDenomScaled___closed__1, &lp_local__cert__phase_LocalCertPhase_secondRegimeDenomScaled___closed__1_once, _init_lp_local__cert__phase_LocalCertPhase_secondRegimeDenomScaled___closed__1);
v___x_127_ = lean_int_add(v_d_122_, v___x_126_);
v___x_128_ = lean_nat_add(v_r_121_, v___x_123_);
v___x_129_ = l_Int_pow(v___x_127_, v___x_128_);
lean_dec(v___x_128_);
lean_dec(v___x_127_);
v___x_130_ = lean_int_mul(v___x_124_, v___x_129_);
lean_dec(v___x_129_);
lean_inc(v_r_121_);
v___x_131_ = lean_nat_to_int(v_r_121_);
v___x_132_ = lean_int_sub(v___x_131_, v_d_122_);
v___x_133_ = lean_int_add(v_d_122_, v___x_124_);
v___x_134_ = lean_nat_add(v_r_121_, v___x_125_);
lean_dec(v_r_121_);
v___x_135_ = l_Int_pow(v___x_133_, v___x_134_);
lean_dec(v___x_133_);
v___x_136_ = lean_int_mul(v___x_132_, v___x_135_);
lean_dec(v___x_135_);
lean_dec(v___x_132_);
v___x_137_ = lean_int_add(v___x_130_, v___x_136_);
lean_dec(v___x_136_);
lean_dec(v___x_130_);
v___x_138_ = lean_int_add(v_d_122_, v___x_131_);
lean_dec(v___x_131_);
v___x_139_ = lean_int_add(v___x_138_, v___x_124_);
lean_dec(v___x_138_);
v___x_140_ = l_Int_pow(v_d_122_, v___x_134_);
lean_dec(v___x_134_);
v___x_141_ = lean_int_mul(v___x_139_, v___x_140_);
lean_dec(v___x_140_);
lean_dec(v___x_139_);
v___x_142_ = lean_int_add(v___x_137_, v___x_141_);
lean_dec(v___x_141_);
lean_dec(v___x_137_);
return v___x_142_;
}
}
LEAN_EXPORT lean_object* lp_local__cert__phase_LocalCertPhase_secondRegimeDenomScaled___boxed(lean_object* v_r_143_, lean_object* v_d_144_){
_start:
{
lean_object* v_res_145_; 
v_res_145_ = lp_local__cert__phase_LocalCertPhase_secondRegimeDenomScaled(v_r_143_, v_d_144_);
lean_dec(v_d_144_);
return v_res_145_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_local__cert__phase_LocalCertPhase(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
lean_initialize_runtime_module();
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
